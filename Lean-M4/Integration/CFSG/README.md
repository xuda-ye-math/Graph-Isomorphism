# AxiomMath/CFSG interfaces

The [M4 joint theorem](../../Isomorphism/SingleExponential/OfCFSG.lean#L61) assumes only [`GI.CFSG`](../../GITheory/FPT/Classification.lean#L20). A [separate M4 application](../../Verification/SingleExponentialOfCFSGAudit.lean#L67) derives the single-exponential result from the three catalogue statements below. It uses the [same internal estimates](../../GITheory/FPT/Blueprint.lean). The optional integration targets in this directory exercise the earlier enumeration interface.

## Catalogue inputs

The compact project proves the [catalogue implications](../../Isomorphism/Enumeration/Catalogue.lean)
under **three explicit group hypotheses**. The [direct application](Main.lean)
is a separate build target for the full classification. A successful smoke
test leaves all three hypotheses open.

| Input to each local theorem | Upstream theorem |
| --- | --- |
| Coverage of finite simple groups | `CFSG.Milestones.cfsg_exhaustiveness` |
| Identification of the native sporadic models with the presentations | `CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group` |
| Solvability of the outer automorphism groups in the nonabelian cases | `CFSG.RankThree.PartOne.SPOR.schreierFor_catalog` |

The integration uses Lean 4.36.0, [AxiomMath/CFSG at `b74053fde8c0`](https://github.com/AxiomMath/CFSG/tree/b74053fde8c09f763d5537cedc5270ef8a8676b0),
[TauCeti at `d91980bdc255`](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
and [Mathlib at `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

## Check the conditional applications

Run from the compact Lean project. These commands need no external CFSG checkout.

```sh
python3 Integration/CFSG/prepare.py
lake build Isomorphism.Enumeration.Catalogue
lake env lean -DwarningAsError=true Integration/CFSG/Smoke.lean
```

[Smoke.lean](Smoke.lean) spells out the three inputs and checks the direct
applications by inspecting their Lean proof terms. It compares the conclusions
with `GI.UniformEnumerationGI` and both sides of `GI.EnumerationEvaluator.evaluator_iff`.
The named bound also unfolds to the formula with the positive prefactor.
A small [Apache 2.0](../../External/cfsg/LICENSE) excerpt reproduces the
upstream inner subgroup, normality proof, quotient and Schreier statement
in a separate namespace. Lean checks the equalities by reflexivity.

With a pinned checkout in `$CFSG_DIR`, compare the source interfaces directly.

```sh
python3 Integration/CFSG/prepare.py --upstream "$CFSG_DIR"
```

This checks the Git revision when available, the [interface file digests](interfaces.sha256),
the compact catalogue sources and data, the three theorem headers and the
excerpt. It accounts for qualified names and module visibility attributes.
These source checks cover selected files. They do not verify the classification proofs.

## Prepare a separate native project

Choose **one** command. The destination must be new and outside the source trees.
Preparation runs offline with Python 3.9 or later.

To let Lake fetch the pinned CFSG repository at build time, run

```sh
python3 Integration/CFSG/prepare.py ../gi-native
```

To reuse the source directories of an existing full checkout, run

```sh
python3 Integration/CFSG/prepare.py --upstream "$CFSG_DIR" ../gi-native
```

The script copies the graph sources and gives Lake a fresh manifest. It omits
both compact libraries and all existing build directories. With a checkout,
the new CFSG package has its own root and relative links to the `CFSG`,
`Certificates` and `Comparator` source directories. Keep that checkout in place
and unchanged. Lake resolves TauCeti and Mathlib from the pinned manifest.

```sh
cd ../gi-native
unset LEAN_PATH LEAN_SRC_PATH
export LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR="$PWD/.lake/cache"
lake build CFSGIntegration.Smoke
```

This repeats the conditional test against native catalogue imports.
The optional `lake build CFSGIntegration.Signature` also compares the excerpt
with the actual upstream definitions of `inner`, `Outer` and `SchreierFor`.
Both tests avoid the three provider modules and their certificates.

## Full classification build

Only the following target imports the provider proofs. Allow for the full
classification dependencies, including thousands of certificate modules.

```sh
lake build CFSGIntegration.Main
```

The entry declares `GI.enumeration_main`, `GI.enumeration_explicit` and `GI.enumeration_run`.
It checks the closed statements, the three direct proof terms and the axiom
dependencies. Both the conditional and full checks reject dependencies outside
`propext`, `Classical.choice` and `Quot.sound`. The conditional test's axiom
reports describe implications. The full verification requires the final target
and all three of its reports.
