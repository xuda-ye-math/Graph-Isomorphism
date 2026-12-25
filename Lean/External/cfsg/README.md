# AxiomMath · Classification input

**GitHub repository** <https://github.com/AxiomMath/CFSG>  
**Project and research credits** <https://cfsg.axiommath.ai/>

The [AxiomMath project](https://cfsg.axiommath.ai/) credits Dean Cureton, Vasily Ilin, Bhavik Mehta and Niels Voss as core contributors and lists the full team in its citation.

[Direct import map](Imports.md) · [Supplied input inventory](Inputs.md) · [License](LICENSE) · [Checksums](UPSTREAM.sha256)

This directory preserves 159 CFSG modules and 7 certificate modules imported directly by 68 files in the source build. They are the original upstream files, with their theorem statements and proofs intact. Their further imports belong to the supplied input. The local package declares no compilation target for them.

The [GI classification premise](../../GITheory/FPT/Classification.lean) asks whether every finite simple group belongs to one of the stated families. The [global theorem](../../Verification/GlobalAudit.lean) takes this proposition as an explicit hypothesis.

The [external solver](../GraphIsomorphismLog2/Workspace/Cited/Facts.lean) also imports results from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356). This build accepts two supplied namespaces, CFSG (48,958 modules) and Certificates (11,824 modules). It does not recompile them or count them as locally proved. Their joint SHA-256 inventory is `dbe98ac18bfe3dc2e9dca842316bd5171132b6702659ddd7004f639af1f57cd1`.

[TauCeti.txt](TauCeti.txt) lists the 144 entry modules needed to prepare the input dependencies. Their [source tree](../tau-ceti/) is part of this repository.
