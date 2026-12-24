"""Content checks for the isolated M5 compilation and kernel replay."""
from hashlib import sha256
import os
from pathlib import Path
import re
from audit_log import audit_error, axiom_report, output_error
from lean_source import code_only


# The entry point is also checked as a bundle of exact theorem types in Lean.
TARGETS = (
    "GI.Verification.M5.signatures",
    "GI.log_squared_full_joint_of_cfsg",
    "GI.log_squared_recount_of_cfsg",
    "GI.log_squared_ranges_of_cfsg",
    "GI.LogSquared.advertised_cost",
    "GI.LogSquared.window_cost",
    "GI.log_squared_explicit_of_cfsg",
    "GI.log_squared_services_of_cfsg",
    "GI.LogSquared.QuotientChief.uniform",
    "GI.LogSquared.QuotientChief.Piece.uniform",
    "GI.LogSquared.QuotientChief.Piece.induced",
    "GI.LogSquared.QuotientChief.Piece.projections",
    "GI.LogSquared.QuotientChief.Piece.lands",
    "GI.LogSquared.QuotientChief.Abelian.uniform",
    "GI.LogSquared.QuotientChief.Abelian.values_formula",
    "GI.LogSquared.QuotientChief.Abelian.matrix_formula",
    "GI.LogSquared.QuotientChief.Morphism.uniform",
    "GI.LogSquared.QuotientChief.Piece.aligned",
    "GI.LogSquared.QuotientChief.Orders.uniform",
    "GI.LogSquared.QuotientChief.Calculus.uniform",
    "GI.LogSquared.QuotientChief.Calculus.transport",
    "GI.LogSquared.QuotientChief.Dispatch.uniform",
    "GI.LogSquared.QuotientChief.Morphism.forward_program",
    "GI.LogSquared.StraightLine.uniform",
    "GI.LogSquared.Alphabet.Seven.selector",
    "GI.LogSquared.Alphabet.Seven.uniform",
    "GI.LogSquared.Alphabet.Seven.bounded",
    "GI.LogSquared.Alphabet.Elements.order",
    "GI.LogSquared.Alphabet.Elements.uniform",
    "GI.LogSquared.Alphabet.remaining",
    "GI.LogSquared.Alphabet.NaturalModel.identity",
    "GI.LogSquared.Alphabet.NaturalModel.composition",
    "GI.LogSquared.Alphabet.Elements.identity",
    "GI.LogSquared.Alphabet.Elements.composition",
    "GI.LogSquared.ModuleTest.Action.uniform",
    "GI.LogSquared.ModuleTest.Positive.uniform",
    "GI.LogSquared.ModuleTest.Action.short",
    "GI.LogSquared.ShortDual.SlotInput.correct",
    "GI.LogSquared.ShortDual.SlotInput.rows_iff",
    "GI.LogSquared.ShortDual.SlotInput.minimum",
    "GI.LogSquared.ShortDual.SlotInput.short",
    "GI.LogSquared.ShortDual.uniform",
    "GI.LogSquared.InnerRAM.uniform",
    "GI.LogSquared.MinimalRAM.uniform",
    "GI.LogSquared.QuotientChief.sylow_lift",
    "GI.LogSquared.StraightLine.replace",
    "GI.LogSquared.StraightLine.Evaluate.result",
    "GI.log_squared_vectors_of_cfsg",
    "GI.log_squared_all_vectors_of_cfsg",
    "GI.LogSquared.Wide.Wire.LeafPlay.Root.survey",
    "GI.LogSquared.Wide.Wire.LeafPlay.Root.tensorProgram",
    "GI.LogSquared.Wide.Wire.LeafPlay.Root.exactProduct",
    "GI.LogSquared.Wide.Wire.LeafPlay.Root.liftedBasis",
    "GI.LogSquared.Wide.Wire.LeafPlay.reach",
    "GI.LogSquared.double_order",
    "GI.Verification.M5.classification_iff",
    "GI.Verification.M5.literal_iff",
    "GI.Verification.M5.order_zero",
    "GI.Verification.M5.zero_degree",
    "GI.Verification.M5.negative",
    "GI.Verification.M5.degree_independent",
    "GI.Verification.M5.repeated_components",
    "GI.Verification.M5.rigid",
    "GI.Verification.M5.singleton",
    "GI.Verification.M5.insufficient",
    "GI.Verification.M5.trailing",
    "GI.Verification.M5.missing_list",
    "GI.Verification.M5.strict_charge",
    "GI.Verification.M5.memory_charge",
    "GI.Verification.M5.checked",
)


def validate_log(name, path, source, report):
    if name == "Verification.M5Audit":
        targets = re.findall(r"^\s*#print\s+axioms\s+(\S+)", code_only(source), re.M)
        observed = [n for n, _ in axiom_report.findall(report)]
        if targets != list(TARGETS) or sorted(observed) != sorted(TARGETS):
            return "Incomplete or unexpected M5 audit coverage"
    if "#print" in source and re.search(r"^\s*#print\s+axioms\b", code_only(source), re.M):
        return audit_error(path, source, report, 0)
    if report.strip():
        return output_error(report, axiom_report.findall(report))
    return None


def file_hash(p):
    h = sha256()
    with p.open("rb") as f:
        while data := f.read(1024 * 1024):
            h.update(data)
    return h.hexdigest()


def compiler_parts(obj):
    """Both files are inputs to imported executable code in Lean 4.36."""
    return [obj.with_suffix(".ir"), obj.with_suffix(".ir.sig")]


def local_layout(work, native, graph):
    """Refuse shadow modules, stray build products and unrecorded links."""
    lib = work / "lib"
    expected = {Path(*n.split(".")) for n in graph}
    aliases = {Path(n) for n in ("CFSG", "Certificates", "TauCeti", "Maroti")}
    aliases.update(Path("Workspace") / p.name for p in (native / "Workspace").iterdir()
                   if p.name != "Turing")
    for r in aliases:
        p = lib / r
        if not p.is_symlink() or p.resolve(strict=True) != (native / r).resolve(strict=True):
            raise RuntimeError(f"Unexpected external mapping for {p}")
    suffixes = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
    for p in lib.rglob("*"):
        rel = p.relative_to(lib)
        if rel in aliases:
            continue
        if p.is_symlink():
            raise RuntimeError(f"Unregistered link: {p}")
        if not p.is_dir() and not any(str(rel).endswith(s) and
                                      Path(str(rel)[:-len(s)]) in expected for s in suffixes):
            raise RuntimeError(f"Unregistered product: {p}")


def external_files(native, paths, lean, signatures=False):
    if not signatures:
        yield "toolchain/lean", Path(lean)
    suffixes = (".ir.sig",) if signatures else (".olean", ".olean.server", ".olean.private", ".ir")
    roots = [(n, native / n) for n in ("CFSG", "Certificates", "Maroti", "TauCeti")]
    roots.extend(("Workspace/" + p.name, p) for p in sorted((native / "Workspace").iterdir())
                 if p.name != "Turing")
    roots.extend((f"library-{i}", Path(p)) for i, p in enumerate(paths))
    for key, root in roots:
        if not root.is_dir():
            if root.name.endswith(suffixes):
                yield key, root
            continue
        for directory, folders, files in os.walk(root, followlinks=True):
            folders.sort()
            for f in sorted(files):
                if not f.endswith(suffixes if signatures else (*suffixes, ".so")):
                    continue
                p = Path(directory) / f
                yield key + "/" + p.relative_to(root).as_posix(), p


def external_manifest(native, paths, lean, signatures=False):
    """Bind all visible native modules, including their private proof components."""
    chunks = []
    latest_ns = 0
    for label, p in external_files(native, paths, lean, signatures):
        stat = p.stat()
        fingerprint = file_hash(p)
        if p.stat().st_ctime_ns != stat.st_ctime_ns:
            raise RuntimeError(f"Library changed during hashing: {p}")
        latest_ns = max(latest_ns, stat.st_ctime_ns)
        chunks.append(f"{fingerprint}  {label}\n")
    return "".join(chunks), latest_ns
