# M5 verification record

[Graph theorem](../Integration/LogSquared/Main.lean) · [Literal formulation](../Verification/M5Contract.lean) · [Signature bundle](../Verification/M5Audit.lean) · [Machine costs](../Verification/RECOUNT.md) · [Summary](M5-Summary.json)

The acceptance root is `Verification.M5Audit`. [`GI.log_squared_full_joint_of_cfsg`](../Integration/LogSquared/Main.lean) has one explicit mathematical premise, [`GI.CFSG`](../GITheory/FPT/Classification.lean). One deterministic bit program decides isomorphism, returns a witness on success and generates both full automorphism groups even on failure. The theorem covers all natural $n,d$ with time at most $2^{a\lceil\log_2(d+2)\rceil^2}(n+2)^b$.

## Kernel checks on the accepted products

The final compilation pass covered 18,116 modules. It reused 18,094 validated products. The [signature audit](M5-Axioms.log) contains 70 reports. The recorded checks were complete at 2026-12-24T20:45:06+00:00.

| Scope | Modules | Checked declarations | Theorem bodies | Unsafe or partial non-theorems omitted |
| --- | ---: | ---: | ---: | ---: |
| Project | 17,796 | 239,231 | 149,563 | 732 |
| Bundled sources | 320 | 26,817 | 20,439 | 107 |
| Upstream solver | 2,453 | 85,652 | 67,683 | 107 |

The first two rows partition the compilation pass. The third row covers separately supplied products. Theorem counts include checks of repeated bodies under fresh names. The [trust boundary](#scope-of-the-check) describes the other libraries.

## Reading the evidence

| Check | Record | Interpretation |
| --- | --- | --- |
| Compiler | [Build log](M5-Build.log) · [Events](M5-Compilation.tsv) · [Receipt](M5-success.json) | All runs used an isolated working tree. An interrupted pass can supply individual products for a later run. Only the last complete pass supports this receipt. |
| Sources | [Names](M5-modules.txt) · [Source digests](M5-sources.tsv) · [Imports](M5-graph.json) | Each row has the original source digest and the digest of the file actually checked after [module adaptation](../Integration/LogSquared/module_adapter.py). |
| Program type | [Lean printout](M5-Interface.log) · [Axiom reports](M5-Axioms.log) | An [importing module](../Verification/M5Interface.lean) prints the input and output definitions and actual types. The [signature bundle](../Verification/M5Audit.lean) checks the graph implication and separate services against explicit statements. An explicit hypothesis appears in the type and is not listed as a Lean axiom. |
| Project | [Kernel log](M5-Replay.log) · [Layers](M5-layers.txt) · [Receipt](M5-replayed.json) | The kernel checks declarations from the compiled private view. The report includes the negative signature controls and selected dependencies of the actual proof terms. |
| Declaration paths | [Path table](M5-Paths.log) · [Checker](../Verification/M5Paths.lean) | Follow references in private declaration values from nine public roots to 51 selected dependencies. |
| Bundled sources | [Kernel log](M5-source-kernel.log) · [Receipt](M5-source-kernel.json) | The GraphIso and Workspace.Turing modules used by the project are rechecked separately. They count toward the compiler total exactly once. |
| Upstream solver | [Source and product digests](M5-solver.tsv) · [Imports](M5-solver-graph.json) · [Kernel log](M5-solver-kernel.log) · [Receipt](M5-solver-kernel.json) | The separate Workspace and Maroti closure supplies the short string program. The [source inventory](M5-solver.json) records upstream diagnostics and the proof patch. |
| Other external libraries | [Archives](M5-archives.json) · [Binding](M5-bind.json) | The selected CFSG, Certificates and TauCeti products match the pinned archive inventory. The mounted foundation and compiler signatures are bound to this build and replay. |

The path table distinguishes imports from syntactic dependencies. For example, the graph proof reaches `listing_generates` through the fixed-width trials. The independent cost statement also reaches `sameRun`. A joint theorem can expose a path through one of its other conclusions. Reading the path table alone cannot determine which subroutine runs on a given input. That question is handled by the [machine proofs](../Verification/RECOUNT.md).

The [compilation table](M5-Compilation.tsv) includes an earlier failed attempt at `Integration.LogSquared.Exports` at 20:07:44 UTC on 24 December 2026. The old source left the type of the rendering proof implicit. The [checked source](../Integration/LogSquared/Exports.lean) gives its type explicitly. The final pass compiled this module at 20:11:37 UTC and the importing audit at 20:11:40 UTC. The build receipt and the last kernel layer refer to this final version.

The [outline check](M5-Outline.log) resolves names in the [outline](../Verification/pp.tsv) and [proof map](../Verification/explorer/current.tsv). A resolved name locates a declaration. Compare the hypotheses, outputs and costs separately when using a proof outside the selected route.

### Scope of the check

The isolated build starts from a directory reserved for M5. [`check-m5`](../Integration/LogSquared/check-m5) removes the compact project library from the search path and compiles the import closure of the audit. Its source-to-module adapter makes imports and helper visibility explicit and contains targeted elaboration changes. Review both the adapter and the theorem signatures when comparing the original files with the checked copies.

The accepted pass preserves cached products. Reuse requires a matching source and recursive import fingerprint, the compiler settings, the recorded product and diagnostic hashes, and unchanged mounted dependencies. Within one attempt, recompiling a dependency forces downstream checks. Across interruptions the final exporter checks that the last actual compilation of every local module follows the last compilation of each direct local dependency. [Layer replay](../Verification/m5_replay.py) reads these products into fresh kernel environments. It checks the partition and revalidates the inputs and products. The [Lean driver](../Verification/M5Replay.lean) checks repeated generated theorems under fresh names. The omission count covers unsafe or partial non-theorems. A skipped theorem or a new axiom fails the check.

The [native provider](../Integration/LogSquared/StringProvider.lean) uses [Workspace](https://github.com/mahdi-jfri/GraphIsomorphismLog2/tree/e8619b6f6d1ec3be87b79aa1de09359e856e51aa) and the Maroti revision recorded in [M5-solver.json](M5-solver.json). The arithmetic [patch](../Integration/LogSquared/FreshHier.patch) changes the proof of one estimate. The [compact catalogue](../External/cfsg/README.md) and the native cache are distinct inputs. The source inventory pairs digests of the pinned sources with existing products and build reports. It does not establish reproducible compilation from those sources. The solver replay checks the proof bodies in the products. The archive check compares bytes. It does not rebuild the classification or remove it as a hypothesis. The Lean kernel and toolchain, imported Mathlib and the remaining external libraries are trusted. The ordinary Lean axioms permitted by the audit are `propext`, `Classical.choice` and `Quot.sound`.

## Checking locally

Run the commands below from the Lean directory. The first command checks the recorded files. The second compares the source tree to the recorded build and checks the card index. The third checks the proof-outline inventory. `Verification/status` also regenerates the offline import viewer.

```sh
(cd Logs && sha256sum --quiet -c M5-Checksums.sha256)
Verification/status
Verification/coverage --check
```

With the retained M5 working directory, inspect the last observed event or validate the complete evidence against the installed files.

```sh
python3 -B Verification/m5_evidence.py --progress
GI_GIB=4 Verification/guard python3 -B Verification/m5_evidence.py
```

The published checksums establish consistency of the exported files. The retained working directories contain the full library manifests, individual product receipts and archive rows. Only the second command validates the receipts against the live products and reruns the client and declaration path checks. The progress command can include observations from multiple attempts.

### Incremental verification

The following commands describe the private workspace layout. They require the pinned Lean toolchain and Lake packages, native library directory and original source and archive records. The native library contains CFSG, Certificates, TauCeti, Maroti and Workspace. The project supplies its own Workspace.Turing modules. Paths to cached libraries are part of the identity of a working directory. Avoid mixing evidence from different layouts.

```sh
set -eu
native=../.work/lean/native
work=.lake/m5-isolated
evidence=.lake/m5-foundation
Integration/LogSquared/check-m5 "$native/lib" --work "$work" --jobs 3 --resume --replay
python3 -B Verification/m5_dependencies.py solver --work "$work" --evidence "$evidence" --gib 12 --mb 270 --resume
python3 -B Verification/m5_dependencies.py source --work "$work" --evidence "$evidence" --gib 8 --mb 270 --resume
GI_GIB=2 Verification/guard python3 -B Verification/m5_foundation.py bind "$native/lib" "$evidence" --work "$work"
GI_GIB=4 Verification/guard python3 -B Verification/m5_evidence.py --work "$work" --evidence "$evidence"
```

For an independent attempt, use another working directory and another evidence directory. The [foundation checker](../Verification/m5_foundation.py) can regenerate the two input inventories below from the retained archives, local Git checkouts at the pinned revisions, and solver build reports. Prepare those inventories before running the dependency checks. Set `leantar` to the executable in the pinned Lean toolchain.

```sh
leantar="$(dirname "$(cat "$work/lean")")/leantar"
GI_GIB=2 Verification/guard python3 -B Verification/m5_foundation.py archives "$native/lib" "$evidence" \
    --cfsg "$native/../cfsg.modules.jsonl" --tau "$native/TauCeti.modules.jsonl" \
    --archives "$native" --leantar "$leantar"
GI_GIB=2 Verification/guard python3 -B Verification/m5_foundation.py solver "$native/lib" "$evidence" \
    --workspace "$native/../hj" --maroti "$native/../maroti" --reports "$native/reports"
```

To export the checked evidence to a new directory, add `--out DIR` to the final `m5_evidence.py` command. The compiler, kernel and status checks are separate. The [outline index](../Verification/pp.tsv) also contains alternative arguments outside the M5 proof. To check its declaration references locally, both the isolated products and the supplemental compact modules must be available.

```sh
GI_GIB=2 Verification/guard "$(cat "$work/lean")" -j2 -DwarningAsError=true \
    --run Verification/M5References.lean "$work/lib" "$work/modules.txt" \
    Verification/pp.tsv Verification/explorer/current.tsv
```
