# External libraries for graph isomorphism

This table lists the external libraries used in the Lean proof of graph isomorphism at bounded maximum degree. It identifies the authors of each formalization, links to the original GitHub repository, and explains where the proof uses their work. Follow a library name to find the local sources, the exact upstream revision, the license, and any changes made for this project.

The proof uses two distinct ingredients from finite group theory. **Tau Ceti** supplies concrete presentations of the 26 sporadic groups. **AxiomMath** supplies results used by the string isomorphism solver and the proof of Maróti’s bound. The graph isomorphism theorem still assumes [`GI.CFSG`](../GITheory/FPT/Classification.lean), which says that every finite simple group is isomorphic to a group in one of the listed families.

| Library and local source | Authors and contributors | GitHub repository | Role |
|---|---|---|---|
| [CFSG and Certificates](cfsg/) | **AxiomMath** · [Dean Cureton, Vasily Ilin, Bhavik Mehta, Niels Voss and collaborators](https://cfsg.axiommath.ai/) | <https://github.com/AxiomMath/CFSG> | Finite group results supplied as external inputs |
| [Tau Ceti](tau-ceti/) | [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/graphs/contributors) | <https://github.com/TauCetiProject/TauCeti> | Group models and sporadic presentations |
| [GraphIso](graph-iso-lean/) | [Troy Lee](https://github.com/troyjlee/graph-iso-lean/graphs/contributors) | <https://github.com/troyjlee/graph-iso-lean> | Permutation group algorithms and machine simulation |
| [GraphIsomorphismLog2](GraphIsomorphismLog2/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismLog2/graphs/contributors) · [algorithm with MohammadTaghi Hajiaghayi](https://arxiv.org/abs/2611.01399) | <https://github.com/mahdi-jfri/GraphIsomorphismLog2> | String isomorphism algorithm and its running time |
| [Maróti](MarotiOrdersOfPrimitiveGroups/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/graphs/contributors) · [theorem by Attila Maróti](https://doi.org/10.1016/S0021-8693(02)00646-4) | <https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups> | Primitive group order bound |
| [Mathlib and its dependencies](../lake-manifest.json) | [Lean community](https://github.com/leanprover-community/mathlib4/graphs/contributors) | <https://github.com/leanprover-community/mathlib4> | Only Mathlib uses a cache. All eight prerequisites build from source. |

## What the build verifies

The [build](../Verification/guard) compiles 22,915 modules from source, including 17,794 project modules and 5,121 modules from the libraries above. The [global audit](../Verification/GlobalAudit.lean) checks the theorem statements and their axioms. It leaves the classification hypothesis explicit.

The [AxiomMath import map](cfsg/Imports.md) links each of the 166 directly imported modules to its original source and to the files that use it here. These sources are included for inspection. The build checks the supplied `CFSG` and `Certificates` files separately and excludes them from the compilation count.
