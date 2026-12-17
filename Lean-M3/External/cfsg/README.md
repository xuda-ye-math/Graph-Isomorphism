# The classification catalogue

These files come from [AxiomMath/CFSG at `b74053fde8c0`](https://github.com/AxiomMath/CFSG/tree/b74053fde8c09f763d5537cedc5270ef8a8676b0).
The [Apache 2.0 license](LICENSE) accompanies the source and the original data files.

The compact build uses `CFSG.Blueprint.Catalog`, its model definitions, and
`CFSG.LieType.Chevalley.RankOneGaussian`. Every changed file carries a notice.
Only public imports were changed. For example, importing the needed matrix
definitions directly avoids loading all of Mathlib. The declaration bodies
and the matrix data are unchanged.

`Verification/cfsg-check` reconstructs the original bytes by restoring the
import positions recorded in [IMPORTS.json](IMPORTS.json) and compares the
result with [UPSTREAM.sha256](UPSTREAM.sha256). Pass `--upstream PATH`
to compare every reconstructed file against a local copy of that commit.

The compact build proves a reduction. It does not include the proof of
classification. The full build must supply the following three theorems
from one consistent version of the upstream library.

| Source theorem | Mathematical role |
| --- | --- |
| [`CFSG.Milestones.cfsg_exhaustiveness`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Milestones/CFSG_exhaustiveness.lean) | Every finite simple group belongs to the catalogue. |
| [`CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/RankThree/PartOne/TCB/Sporadic.lean) | Each native sporadic model is isomorphic to the corresponding presentation. |
| [`CFSG.RankThree.PartOne.SPOR.schreierFor_catalog`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/RankThree/PartOne/SPOR/Final.lean) | The quotient of the automorphism group by inner automorphisms is solvable in every nonabelian simple case in the catalogue. |

This project constructs a nontrivial homomorphism in each of the two Ree cases.
No small-rank order
formula or algorithmic estimate is taken as an additional input. A full
build replaces the compact source with the upstream package. The two
implementations of the same module names must never share a search path.
