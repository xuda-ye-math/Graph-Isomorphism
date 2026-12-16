# Tau Ceti sporadic presentations

| Item | Value |
| --- | --- |
| Source | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) |
| Commit | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| License | [Apache License 2.0](LICENSE) |
| Selected root | [Sporadic.Presentation](TauCeti/GroupTheory/SpecificGroups/CFSG/Sporadic/Presentation.lean) |
| Selection | 38 source files in its transitive Tau Ceti import closure, copied without edits |
| Upstream toolchain | Lean 4.36.0 |
| Provenance | [SHA-256 manifest](UPSTREAM.sha256) relative to the upstream repository root |

The [index](TauCeti/GroupTheory/SpecificGroups/CFSG/Index.lean) enumerates the 26 sporadic names. Each name selects an explicit finite [presentation](TauCeti/GroupTheory/Presentation/GroupPresentation.lean). The group assigned to a presentation is the quotient of a free group by its defining relators. Finiteness of the list of generators and relations alone says nothing about the order of the presented group.

The project uses the sporadic part of this catalog in [`GI.CFSG`](../../GITheory/FPT/Classification.lean). The Lie-type alternatives use the project's own concrete group models. Equivalence with the entire upstream classification statement would require additional identifications of those models.

## Verification

Run [`Verification/tauceti-check`](../../Verification/tauceti-check) from the Lean project to check the license, the 38 source digests and the exact import closure. The initial selection verified each Git blob against the pinned upstream tree. The check runs offline.

After building the libraries, [`Verification/CFSGAudit.lean`](../../Verification/CFSGAudit.lean) expands the complete classification premise and checks the logical dependencies of all imported Tau Ceti theorems. This audit checks a statement and the proofs using it. The classification premise itself remains an assumption.

