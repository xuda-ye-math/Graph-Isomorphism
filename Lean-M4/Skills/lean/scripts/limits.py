"""Resource limits shared by the Lean checker and the single-turn agy client."""
from contextlib import contextmanager
from dataclasses import dataclass
import errno
import fcntl
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import uuid

GI_ROOT = Path(__file__).resolve().parents[3]
GIB = 1 << 30
RESERVE = 12
JOBS = 2


class Halt(Exception):
    """Do not automatically launch another child after a resource or setup issue."""


@dataclass
class Result:
    code: int
    out: bytes
    err: bytes
    seconds: float
    peak_mib: int
    cap_gib: int


def available():
    with open("/proc/meminfo") as f:
        return next(int(x.split()[1]) / (1 << 20) for x in f if x.startswith("MemAvailable:"))


@contextmanager
def reservation(cap):
    """Share two worker slots across Codex sessions. The GI guard also counts our jobs."""
    if cap not in (2, 4, 6, 8, 12):
        raise Halt("Unsupported memory cap")
    root = Path(f"/run/user/{os.getuid()}/codex-lean")
    root.mkdir(mode=0o700, exist_ok=True)
    if root.is_symlink() or root.stat().st_uid != os.getuid():
        raise Halt("Unexpected lock directory")
    chosen = None
    try:
        with (root / "gate").open("a") as gate:
            fcntl.flock(gate, fcntl.LOCK_EX)
            other = 0
            for i in range(JOBS):
                fd = (root / str(i)).open("a+")
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    fd.seek(0)
                    n = fd.read(8).strip()
                    other += int(n) if n in {"2", "4", "6", "8", "12"} else 12
                    fd.close()
                else:
                    if chosen is None:
                        chosen = fd
                    else:
                        fd.close()
            if chosen is None or available() < RESERVE + other + cap:
                raise Halt("No free worker slot or insufficient RAM above the 12 GiB reserve")
            chosen.truncate(0)
            chosen.write(str(cap))
            chosen.flush()
        yield
    finally:
        if chosen is not None:
            chosen.close()


def stop(p, unit):
    if p.poll() is not None:
        return
    # The GI wrapper handles SIGTERM and explicitly stops its own service.
    if unit:
        subprocess.run(["systemctl", "--user", "stop", unit], capture_output=True,
                       timeout=8, check=False)
    if p.poll() is None:
        p.terminate()
    try:
        p.wait(8)
    except subprocess.TimeoutExpired:
        p.kill()
        p.wait()


def run(root, cwd, cmd, *, cap, seconds, stdin=b""):
    """Use only capped transient services. Never rerun a failed command unguarded."""
    gi = root.resolve() == GI_ROOT
    wrapper = GI_ROOT / "Verification/guard"
    if gi and not wrapper.is_file():
        raise Halt("The GI memory guard is missing")
    env = dict(os.environ, GI_GIB=str(cap))
    payload = ["/usr/bin/timeout", "--kill-after=3s", str(seconds), *cmd]
    unit = None
    if gi:
        args = [sys.executable, "-I", str(wrapper), "/usr/bin/env", "-C", str(cwd),
                f"PWD={cwd}", *payload]
    else:
        unit = f"lean-neon-{uuid.uuid4().hex}.service"
        args = ["systemd-run", "--user", "--wait", "--quiet", "--collect", "--pipe",
                "--expand-environment=no", f"--unit={unit}", f"--working-directory={cwd}",
                "-p", f"MemoryMax={cap}G", "-p", f"MemoryHigh={cap * 840}M",
                "-p", "MemorySwapMax=0", "-p", "TasksMax=128", "-p", "TimeoutStopSec=3",
                "-p", f"RuntimeMaxSec={seconds + 8}", "--", *payload]
    with (reservation(cap), tempfile.TemporaryFile() as inp,
          tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err):
        inp.write(stdin)
        inp.seek(0)
        start = time.monotonic()
        peak = 0
        p = subprocess.Popen(args, cwd=cwd, stdin=inp, stdout=out, stderr=err,
                             start_new_session=True, env=env)
        cg = Path(f"/sys/fs/cgroup/user.slice/user-{os.getuid()}.slice/"
                  f"user@{os.getuid()}.service/app.slice") / (unit or f"gi-check-{p.pid}.service")
        try:
            while p.poll() is None:
                if time.monotonic() - start > seconds + (134 if gi else 14):
                    raise Halt("The guarded process did not terminate on time")
                if available() < RESERVE:
                    raise Halt("Stopped at the 12 GiB host reserve")
                if sum(os.fstat(f.fileno()).st_size for f in (out, err)) > (4 << 20):
                    raise Halt("Worker output limit exceeded")
                try:
                    peak = max(peak, int((cg / "memory.peak").read_text()))
                    stat = dict(x.split() for x in (cg / "memory.stat").read_text().splitlines())
                    private = sum(int(stat.get(key, 0)) for key in ("anon", "kernel", "shmem"))
                    if private * 10 >= 9 * cap * GIB:
                        raise Halt("Private memory reached 90% of the worker cap")
                except OSError as exc:
                    # The transient cgroup can disappear during a read.
                    if exc.errno not in (errno.ENOENT, errno.ESRCH, errno.ENODEV):
                        raise
                time.sleep(0.10)
        finally:
            stop(p, unit)
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read(4 << 20), err.read(4 << 20)
        if (p.returncode in (125, 137, -signal.SIGKILL)
                or b"Memory guard:" in stderr or b"memory reservations occupied" in stderr
                or b"oom-kill" in stderr.lower() or available() < RESERVE):
            raise Halt("The memory guard stopped the worker or refused admission")
        return Result(p.returncode, stdout, stderr, round(time.monotonic() - start, 3),
                      peak // (1 << 20), cap)
