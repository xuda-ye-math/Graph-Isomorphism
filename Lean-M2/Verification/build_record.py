"""Record fresh project modules after a successful full build.

Only modules in the frozen import closure are eligible. Changing an input,
an object or the toolchain invalidates the corresponding evidence. The
record is local to the build tree and never certifies the final theorem.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

RECORD = Path('.lake/gi-build-record.json')
CONFIG = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')


def digest(p):
    return sha256(Path(p).read_bytes()).hexdigest()


def signature(p):
    stat = p.stat()
    return [stat.st_size, stat.st_mtime_ns]


def obj_of(src):
    rel = str(src).removeprefix('External/graph-iso-lean/').removeprefix('External/tau-ceti/').removeprefix('External/cfsg/')
    return Path('.lake/build/lib/lean') / Path(rel).with_suffix('.olean')


def snapshot_inputs(manifest):
    inputs = {}
    for line in manifest.read_text().splitlines():
        key, path = line.split('  ', 1)
        if not path.startswith('Lean/'):
            continue
        path = path[5:]
        # Audit and integration sources are frozen but produce no library objects.
        if path in CONFIG or (path.endswith('.lean') and not path.startswith(('Verification/', 'Integration/'))):
            if digest(path) != key:
                sys.exit('A build input changed during verification. Rebuild ' + path)
            inputs[path] = key
    return inputs


def save(manifest, log):
    lines = log.read_text().rstrip().splitlines()
    if not lines or not re.fullmatch(r'Build completed successfully \([1-9]\d* jobs?\)\.', lines[-1]):
        sys.exit('No successful Lake build recorded.')
    inputs = snapshot_inputs(manifest)
    cfg = {name: inputs.pop(name) for name in CONFIG}
    files = {}
    for p, key in inputs.items():
        obj = obj_of(p)
        if not obj.is_file() or not obj.stat().st_size:
            sys.exit('Missing or empty build product ' + str(obj))
        files[p] = [key, *signature(obj)]
    for root in ('GIModel', 'GITheory', 'GIReduce', 'GIMachine', 'Isomorphism'):
        if root + '.lean' not in files:
            sys.exit('Missing library root ' + root)
    tmp = RECORD.with_suffix('.json.tmp')
    tmp.write_text(json.dumps({'config': cfg, 'modules': files}, sort_keys=True) + '\n')
    tmp.replace(RECORD)
    print('Recorded current build products for', len(files), 'Lean source files.')


def current():
    if not RECORD.exists():
        return {}
    record = json.loads(RECORD.read_text())
    if record.get('config') != {name: digest(name) for name in CONFIG}:
        return {}
    return record['modules']


def matches(record, source, obj):
    row = record.get(str(source))
    return bool(row and obj.is_file() and row[1:] == signature(obj) and digest(source) == row[0])


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('Usage: python3 Verification/build_record.py <inputs.sha256> <libraries.log>')
    save(Path(sys.argv[1]), Path(sys.argv[2]))
