# M4 verification record

[Joint theorem](../Isomorphism/SingleExponential/OfCFSG.lean#L61) · [Only mathematical premise](../GITheory/FPT/Classification.lean#L20) · [Reproduction](../README.md#verification) · [Original record](M4-README.md) · [M3 archive](../../Lean-M3/Logs/README.md)

On 19 December 2026 Lean checked the existence of a single deterministic bit RAM program for graph isomorphism. Under `GI.CFSG` the program decides isomorphism and returns one isomorphism on every positive instance. Both the promised and the measured degree formulations use the same program and constants. The total charge for input, execution and output is at most $2^{ad}(n+2)^b$.

## Build and checks

| Evidence | Verified scope |
| --- | --- |
| [Cache isolation](M4-Cache.log) and [backup readback](M4-Backup.log) | The previous project cache was set aside after verification. The pinned Lean 4.36.0 toolchain and installed packages, including Mathlib, were retained. |
| [Build transcript](M4-Build.log), [batches](M4-Batches.log) and [index](M4-Compilation.tsv) | 11,021 local modules and 349 bundled modules, each compiled exactly once in the clean run. All 37 batches passed, followed by a successful `--no-build` check. |
| [Object comparison](M4-Comparison.log) | All 12,068 active object files and parts matched by SHA-256 on the original host. Nine old objects without current sources were absent. |
| [Incremental checks](M4-Incremental.log) and [checks after rebuilding](M4-Check.log) | All 495 audits passed in each run against the same sources. See the [incremental](M4-Incremental-Audits.tsv) and [clean](M4-Audits.tsv) indexes and [individual reports](../Verification/logs/). |
| [Signature comparison](M4-Signature.log) and [controls](M4-Controls.log) | The independent restatement and exported theorem have identical types and universe parameters. Lean accepted the original type and rejected all 34 modified types at the attempted application. |
| [Axiom audit](../Verification/logs/AxiomAudit.log), [classification](M4-CFSG.log) and [dependencies](M4-Dependencies.log) | The five local libraries contain 111,084 theorem declarations. The joint theorem depends only on the logical axioms `propext`, `Classical.choice` and `Quot.sound`. Classification is an explicit hypothesis. |
| [Replay source](M4Replay.lean) and [output](M4-Replay.log) | The Lean kernel checked 200,919 declarations, including all 132,413 theorem bodies across the eight libraries. It used fresh names for 899 repeated bodies. All 701 unsafe or partial declarations skipped by standard replay were non-theorems. |
| [Proof inventory](M4-Inventory.log), [outline validation](M4-PP.log) and [layout tests](M4-Graph.log) | The graph has 42 reachable proof steps and 58 arrows. The outline index contains 147 selected declaration links. |
| [Resources](M4-Guards.tsv) | All 49 guarded jobs exited successfully. The largest measured peak per job was 5.75 GiB. |

The clean build ran from 05:45:13 to 08:17:48 UTC, taking **2 h 32 min 35 s**. The audits and kernel replay then ran in parallel. Replay finished at 08:46:57 UTC, **3 h 1 min 44 s** after the build began. These times describe one installation.

In Lake output, `✔ Built` marks a successful build. For example, [`Paths.Fail`](../Isomorphism/SingleExponential/Auxiliary/Operators/Paths/Fail.lean) is the module that finds the first stage at which a test fails during the algorithm. Its name appears in the [successful batch 35](../Verification/logs/build-20261219T054513.956900Z/35.log).

## File layout

The [original log manifest](M4-SHA256SUMS) preserves the 28 recorded files byte for byte. In those records, `Lean/` was the source root and `Pseudo-Proofs/` was its sibling. In this distribution the source root is `Lean-M4/` and the [outline](../Pseudo-Proofs/README.md) is inside it. Absolute paths and backup locations in the original reports refer to the build host. For local verification use the [public commands](../README.md#verification) and run the following inside `Lean-M4/`.

```sh
python3 -B Verification/check-release
(cd Logs && sha256sum --quiet -c M4-SHA256SUMS)
```

The [release check](../Verification/check-release) verifies the [recorded inputs](M4-Inputs.sha256) after path translation. All Lean files match their original hashes. The two backup utilities specific to the build host are omitted. The [distribution list](../Verification/Distribution.sha256) identifies the adjusted verification helpers, navigation paths, outline introduction and references. The 76 numbered outline files are unchanged. The [record inventory](../Verification/Record.sha256) covers the supplementary material, including the raw transcripts. Comparing hashes checks file integrity. The [full procedure](../README.md#reproduce-the-checks) runs Lean.

The [object hashes](M4-Objects.sha256) support the original same-host comparison. A different build location or installation may produce different bytes. The theorem does not assert a numerical choice of $a,b$, extraction of an executable, recovery of automorphism groups or classification itself.
