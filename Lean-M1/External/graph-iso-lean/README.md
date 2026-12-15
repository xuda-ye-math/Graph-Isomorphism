# GraphIso source dependency

| Item | Value |
|---|---|
| Source | [troyjlee/graph-iso-lean](https://github.com/troyjlee/graph-iso-lean/tree/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean) |
| Commit | `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a` |
| License | [Apache License 2.0](LICENSE) |
| Selected source | 299 upstream modules in the import closure of [Wielandt.Final](GraphIso/Wielandt/Final.lean) and [TM.Main](GraphIso/TM/Main.lean) |
| Local aggregator | [GraphIso.lean](GraphIso.lean) |
| Upstream toolchain | Lean 4.35.0-rc2 |
| Project toolchain | Lean 4.37.0 and [Mathlib 28abb374316](https://github.com/leanprover-community/mathlib4/commit/28abb374316851c5ad0d846fde4dd78a8d818faf) |
| Provenance | [Original SHA-256 digests](UPSTREAM.sha256) relative to the upstream `lean/` directory and [compatibility patch](lean-4.37.0.patch) |

## Compatibility changes

The patch records the differences from the 299 upstream files, including
the notice at the beginning of every modified source file. Keep the original
digests unchanged. A reverse patch must recover the corresponding sources
byte for byte.

| Area | Changes |
| --- | --- |
| Permutations | Use finite supports explicitly and import their cardinality lemmas. |
| List and set reasoning | Use the current nonemptiness and sublist lemmas, and state set membership explicitly where needed. |
| Algebra and counting | Import the cyclic subgroup, pointwise cardinality and product coprimality results. Pass the current arguments to the logarithm lemmas. |
| Elaboration | Qualify identifiers and remove redundant tactic branches reported by Lean. |

## Verification

The selected modules provide the string solver, costed algorithms and stack
compiler. Upstream examples, comparator stubs and the one-tape conversion are
outside the import closure.

Run `Verification/graphiso-check` from the Lean directory to reconstruct the
originals in a temporary directory and verify every digest. After a guarded
library build, run `GI_GIB=12 Verification/guard lake env lean -j2 -M 8600 -DwarningAsError=true Verification/UpstreamAudit.lean`.
It checks the theorem dependencies of the selected modules and reports the
axioms used by the two exported results. The [project README](../../README.md#verification)
explains how to check the full proof of fixed-parameter tractability under CFSG.
