# GraphIso source dependency

| Item | Value |
|---|---|
| Source | [troyjlee/graph-iso-lean](https://github.com/troyjlee/graph-iso-lean/tree/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean) |
| Commit | `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a` |
| License | [Apache License 2.0](LICENSE) |
| Selected source | 299 upstream modules in the import closure of [Wielandt.Final](GraphIso/Wielandt/Final.lean) and [TM.Main](GraphIso/TM/Main.lean) |
| Local aggregator | [GraphIso.lean](GraphIso.lean) |
| Upstream toolchain | Lean 4.35.0-rc2 |
| Project toolchain | Lean 4.36.0 and [Mathlib fc4f59e577f](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| Provenance | [Original SHA-256 digests](UPSTREAM.sha256) relative to the upstream `lean/` directory and [compatibility patch](lean-4.36.0.patch) |

## Compatibility changes

The patch adapts 23 of the 299 upstream files. Four imports supply facts
about pointwise products, lists, cyclic subgroups and greatest common
divisors. The other changes affect proofs and the notices at the top of
the modified files. The definitions and theorem statements keep their
original text. Applying the patch in reverse recovers the upstream files
byte for byte.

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
