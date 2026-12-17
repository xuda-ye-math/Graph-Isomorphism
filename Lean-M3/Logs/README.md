# Clean build and verification record

This directory records the clean build of the conditional degree-dependent running time. Read [the joint theorem](../Isomorphism/Enumeration/OfCFSG.lean) together with [the classification premise](../GITheory/FPT/Classification.lean). The sole mathematical premise is the covering statement in `GI.CFSG`.

The clean build started after the project build directory, Lake configuration artifacts and both generated proof records had been removed. The pinned Lean toolchain and the installed package dependencies, including Mathlib, were retained. Each of the five local libraries and the three source libraries bundled under `External` was compiled from source. The compact catalogue check verifies three applications against their types. It does not prove the classification.

## Results on 17 December 2026

| Check | Observed result |
| --- | --- |
| Fresh build | 9,439 project modules and 349 bundled modules. Each of the 9,788 appears exactly once in a Lake `Built` record. All 32 batches completed. |
| Object files | All 10,486 hashes verified, including both additional parts for each of the 349 split modules. Lake confirmed the eight targets were up to date with `--no-build`. |
| Lean audits | 477 of 477 passed. The joint theorem takes `GI.CFSG` as an explicit argument. Its logical axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Type checks | Lean accepted the requested specification and rejected 21 changed signatures. |
| Kernel replay | All 113,603 theorem bodies checked. Standard replay skipped 650 unsafe or partial declarations, none of them theorems. |

The [axiom audit](../Verification/logs/AxiomAudit.log) covers 92,274 theorem declarations in the five project libraries. Replay also includes the three bundled libraries, reads private proof bodies and assigns fresh names to repeated proofs before checking them. This accounts for the different scopes of the two counts.

The first attempt reached the system task limit with four Lake workers. Its output was isolated before the successful run began with an empty project cache. To reproduce the batch settings, use `GI_GIB=12 Verification/build --size 320 --threads 2` from `Lean/`. The build command reuses existing objects when present. The two `--no-build` records reflect a repeated log check of the same objects. Lake reported `All targets up-to-date` on both runs.

## Files

| Evidence | What it records |
| --- | --- |
| [Cache clearance](M3-Cache.log) and [backup readback](M3-Backup.log) | The archive was checked before cache removal. After the new build a separate streaming read verified all 81,328 saved cache files and 10,428 inputs against the original hashes. |
| [Build](M3-Build.log) and [batch targets](M3-Batches.log) | Complete compiler output in batch order, followed by a separate Lake `--no-build` check. |
| [Compilation index](M3-Compilation.tsv) | One record per module, its source, batch, duration and fresh object. |
| [Frozen inputs](M3-Inputs.sha256) and [compiled objects](M3-Objects.sha256) | Run `sha256sum -c Lean/Logs/M3-Inputs.sha256` from the project root. Run `sha256sum -c Logs/M3-Objects.sha256` from `Lean/` on this installation. Object bytes may differ on other installations. |
| [Acceptance](M3-Check.log) and [audit results](M3-Audits.tsv) | All active Lean audits after the clean build. Individual reports and batch files are in [the verification directory](../Verification/logs/). |
| [Before the clean build](M3-Incremental.log) | The complete check performed using the earlier compilation cache. |
| [Signature](M3-Signature.log) | The classification predicate, theorem type and axioms of the installed entry points. The official joint specification audit was repeated in the clean check. |
| [Kernel replay](M3-Replay.log) and [replay source](Replay.lean) | Recheck all theorem bodies from the eight local and bundled libraries in a fresh environment containing their supporting dependencies. The replay reports the number of unsafe or partial non-theorem entries it omits. |
| [Signature controls](M3-Controls.log) and [script](controls.py) | Check the literal specification and reject 21 modified types. A mismatch tests the type of this proof only. |
| [Memory](M3-Guards.tsv) | Limits, observed peak memory and exit status per guarded job. Private usage excludes the file cache. |

After building the eight libraries, run these supplementary checks from `Lean/` with Lean 4.36.0.

```sh
GI_GIB=12 Verification/guard lake env lean -j1 -M 10700 -DwarningAsError=true --run Logs/Replay.lean
GI_GIB=8 Verification/guard lake env python3 -B Logs/controls.py
```

The [inventory](../Verification/logs/Inventory.log) checks source links, theorem signatures and internal dependencies. The [literal audit](../Verification/logs/EnumerationOfCFSGAudit.log) verifies the graph answer, charged time and use of the new implementation. The [joint audit](../Verification/logs/EnumerationJointCatalogueAudit.log) checks that both formulations share the same program and exponents.
