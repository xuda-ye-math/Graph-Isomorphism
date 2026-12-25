# External libraries for graph isomorphism

This table lists the external libraries used in the Lean proof of graph isomorphism at bounded maximum degree. It identifies the authors of each formalization, links to the original GitHub repository, and explains where the proof uses their work. Follow a library name to find the local sources, the exact upstream revision, the license, and any changes made for this project.

**AxiomMath** proves the classification of finite simple groups using **Tau Ceti**’s indexed list. The [family comparisons](../Equivalence/Families.lean#L67-L68) transport this result to the precise [`GI.CFSG`](../GITheory/FPT/Classification.lean#L24) statement that the graph proof takes as input. Tau Ceti also supplies the 26 sporadic presentations. The string isomorphism solver and the proof of Maróti’s bound use AxiomMath results independently.

| Library and local source | Authors and contributors | GitHub repository | Role |
|---|---|---|---|
| [CFSG and Certificates](cfsg/) | **AxiomMath** · [Dean Cureton, Vasily Ilin, Bhavik Mehta, Niels Voss and collaborators](https://cfsg.axiommath.ai/) | <https://github.com/AxiomMath/CFSG> | Finite group results supplied as external inputs |
| [Tau Ceti](tau-ceti/) | [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/graphs/contributors) | <https://github.com/TauCetiProject/TauCeti> | Group models and sporadic presentations |
| [GraphIso](graph-iso-lean/) | [Troy Lee](https://github.com/troyjlee/graph-iso-lean/graphs/contributors) | <https://github.com/troyjlee/graph-iso-lean> | Permutation group algorithms and machine simulation |
| [GraphIsomorphismLog2](GraphIsomorphismLog2/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismLog2/graphs/contributors) · [algorithm with MohammadTaghi Hajiaghayi](https://arxiv.org/abs/2611.01399) | <https://github.com/mahdi-jfri/GraphIsomorphismLog2> | String isomorphism algorithm and its running time |
| [Maróti](MarotiOrdersOfPrimitiveGroups/) | [Mahdi JafariRaviz](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/graphs/contributors) · [theorem by Attila Maróti](https://doi.org/10.1016/S0021-8693(02)00646-4) | <https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups> | Primitive group order bound |
| [Mathlib and its dependencies](../lake-manifest.json) | [Lean community](https://github.com/leanprover-community/mathlib4/graphs/contributors) | <https://github.com/leanprover-community/mathlib4> | Only Mathlib uses a cache. All eight prerequisites build from source. |

## What the build verifies

The [graph build](../GI.log) compiled 22,915 modules from source, including 17,794 project modules and 5,121 modules from the libraries above. The [global audit](../Verification/GlobalAudit.lean) checks the statements with their classification hypothesis explicit. The [supplemental build](../CFSG.log) compiled 37 additional modules, including the [application of AxiomMath’s theorem](../Equivalence/Classification.lean#L19-L24) and the [final graph theorem](../Equivalence/Main.lean#L25-L34). Both runs used the same [driver interface](../README.md#verification) for checking external inputs.

The [AxiomMath import map](cfsg/Imports.md) links each of the 166 directly imported modules to its original source and to the files that use it here. These sources are included for inspection. The build checks the supplied `CFSG` and `Certificates` files separately and excludes them from the compilation count.
