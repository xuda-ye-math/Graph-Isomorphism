# The inherited-decomposition compiler and interface

The 52 unmodified Lean sources under Workspace come from
[GraphIsomorphismLog2 at e8619b6f](https://github.com/mahdi-jfri/GraphIsomorphismLog2/tree/e8619b6f6d1ec3be87b79aa1de09359e856e51aa).
The upstream license and notices accompany the source. This subset imports the
permutation group class, the value language, its certified compiler, and the
simulations by a stack program and a Mathlib machine. It shares the project's
Lean and Mathlib revisions.

Run `sha256sum -c UPSTREAM.sha256` here to verify the local copy. To compare
against an upstream checkout at the pinned revision, run the same command
there with the absolute path of this manifest.

The [local contract](../../GIReduce/Bound/LogSquared/HJ/Contract.lean) expands the
root query in [Degree/Interface](https://github.com/mahdi-jfri/GraphIsomorphismLog2/blob/e8619b6f6d1ec3be87b79aa1de09359e856e51aa/Workspace/Degree/Interface.lean).
The [upstream solver](https://github.com/mahdi-jfri/GraphIsomorphismLog2/blob/e8619b6f6d1ec3be87b79aa1de09359e856e51aa/Workspace/Degree/StringFinal.lean)
requires a separate integration build. The subset alone proves no string
running-time theorem. Local cost transfer is checked by
[InheritedStringAudit](../../Verification/InheritedStringAudit.lean).
