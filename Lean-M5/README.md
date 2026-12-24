# Graph Isomorphism at Bounded Maximum Degree is FPT

[Graph theorem](Integration/LogSquared/Main.lean) · [Lean printout](Logs/M5-Interface.log) · [Literal statement](Verification/M5Contract.lean) · [Hypothesis](#the-classification-hypothesis) · [Cost audit](Verification/RECOUNT.md) · [Proof graph](dependencies.html#proof/Main) · [Proof outline](Pseudo-Proofs/README.md) · [Comparison](#comparison-with-the-paper) · [Verification](#verification) · [Evidence](Logs/M5-README.md)

**M5 verified under the classification hypothesis on 24 December 2026 (UTC).** [Verification record](Logs/M5-README.md) · [Machine-readable summary](Logs/M5-Summary.json)

Assume [`GI.CFSG`](GITheory/FPT/Classification.lean#L20). One deterministic bit RAM program decides isomorphism of simple undirected graphs and returns an isomorphism on success. **On both success and failure it returns generating sets for both full automorphism groups.** For graphs on $n$ vertices with maximum degree at most $d$, the [time bound](GIModel/LogSquared.lean) is

$$
T(n,d)\le 2^{a\lceil\log_2(d+2)\rceil^2}(n+2)^b .
$$

The program and the natural numbers $a,b$ are chosen before the graph order, the degree promise, the graphs and the ordering of the adjacency lists. This gives $d^{O(\log d)}n^{O(1)}$ for $n\ge2$ and $d\ge1$. The shifted formula covers all $n,d\ge0$.

| Result | Status | Scope |
| --- | :---: | --- |
| [M5 graph theorem](Integration/LogSquared/Main.lean) | 🟡 | The only mathematical premise is `GI.CFSG`. The same program works for a promised bound and for the actual maximum row length. |
| [Independent cost statement](Verification/M5Audit.lean) | 🟡 | One common program and pair of exponents satisfy the expanded output conditions and the independent execution tally under `GI.CFSG`. |
| [Degree ranges](Isomorphism/LogSquared/Range.lean) | 🟢 | For every program satisfying `FullBound`, elementary estimates give the advertised bound, polynomial ranges and the unrestricted bound. |
| [Tensor coordinates](Isomorphism/LogSquared/LeafRAM/SlotProgram.lean) | 🟢 | A single polynomial program on positive simple modules produces the child, scalar field, slot data, embedded operators and short dual lines for recognized alternating rows. It needs no numerical slot bound. |
| [Transport and vector services](Integration/LogSquared/Exports.lean) | 🟡 | The classification suffices for the separate programs with the displayed input promises. [Interface inventory](GIE-INTERFACES.md). |
| [Classification](GITheory/FPT/Classification.lean) | ⚪ | An explicit hypothesis. Verifying the implication leaves the classification itself open in this development. |

## Reading the theorem

Start with [`GI.log_squared_full_joint_of_cfsg`](Integration/LogSquared/Main.lean). The short predicate [`FullAnswers`](GIModel/FullReply.lean) combines a mathematical answer and an exact run. The second half of the theorem opens the evaluator. To read both claims without following the reduction, open [`Classification` and `Literal`](Verification/M5Contract.lean) and [`checked`](Verification/M5Audit.lean). Lean verifies that the two formulations agree.

* **Input.** The machine receives the graph order and two tables of adjacency lists. Every row lists exactly its neighbors with no duplicates. Any ordering is allowed. The degree promise is absent from the input. Taking a larger promise changes the bound on the run and leaves the result unchanged.
* **Output.** The answer contains an optional permutation and two lists of permutations. The option is empty exactly when no isomorphism exists. Every permutation in its positive branch preserves and reflects adjacency. Each list contains at most $(n+1)^2$ entries. Its generated subgroup equals the full automorphism group of the corresponding graph.
* **Cost.** The input length, the transitions of the [bit RAM](GIModel/Program.lean), the data and address bits of its memory accesses, and the complete output length are charged. [`GI.log_squared_recount_of_cfsg`](Integration/LogSquared/Main.lean) proves the same bound with a second evaluator. [Reading the tally](Verification/RECOUNT.md) takes only a few files.

For example, the [repeated-component check](Verification/M5Contract.lean) pairs two disjoint edges with the empty-edge graph of order four. The negative answer still has to generate the exchange of the edges on one side and the full symmetric group on the other. The [controls](Verification/M5Controls.lean) also cover a singleton, rigid graphs, a proper generated subgroup, a missing list, trailing bits and an insufficient charge.

[`GI.log_squared_ranges_of_cfsg`](Integration/LogSquared/Main.lean) constructs a single program satisfying all the following bounds. The exponents below use the same $a,b$.

| Range | Bit operations, at most |
| --- | --- |
| $n\ge2,\ d\ge1$ | $d^{2a\lfloor\log_2 d\rfloor}n^{8a+2b}$ |
| $n\ge2,\ d\le 2^{C\sqrt{\log_2 n}}$ | $n^{2a\lceil C^2\rceil+8a+2b}$ |
| $\log_2(d+2)\le C\sqrt{\log_2(n+2)}$ | $(n+2)^{2a\lceil C^2\rceil+8a+2b}$ |
| All graph pairs on $n$ vertices | $2^{(a+b)\lceil\log_2(n+2)\rceil^2}$ |

Both polynomial ranges quantify over every real $C$. The exponent in the graph size is fixed once $C$ is fixed.

## The classification hypothesis

For a finite simple group $T$ in universe `Type`, membership in **at least one** of the following families suffices. The declaration below is in namespace `GI` with `GI.Simple` open.

```lean
def CFSG : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    ClassicalFamily T ∨
    SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T ∨
    (∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group))
```

The [family audit](Verification/CFSGAudit.lean) unfolds the fields, classical groups, exceptional constructions, central maps and [26 sporadic presentations](External/tau-ceti/README.md). Lean checks the expansion by definitional equality. The premise makes no assertion about graph algorithms, recognition, generator counts, orders or costs. For instance, the [sporadic estimate](GITheory/FPT/Sporadic.lean) comes from a maximum over the fixed index type. The [automorphism](GITheory/FPT/Estimates.lean) and [outer action estimates](GITheory/FPT/Height.lean) are derived within the proof.

A proof of the displayed coverage statement would discharge the remaining mathematical premise. The implication uses no assumption about recognizing the group families.

## How the program is assembled

The [short-domain bridge](Integration/LogSquared/StringInterface.lean) identifies the exact upstream contract by definitional equality. The [provider](Integration/LogSquared/StringProvider.lean) supplies the program. [Simulation](GIMachine/Window/LogSquared/Simulate.lean) and [direct exits](Isomorphism/LogSquared/ReplayRAM/Choice.lean) charge this computation and its conversions. The [cutoff](GITheory/Bound/LogSquared/Domain.lean) is polynomial in $(d+2)(1+\lceil\log_2(N+2)\rceil)$ for local size $N$.

[Variable-rank traversal](Isomorphism/LogSquared/FrameRAM/CascadeUniform.lean), [numbered frames](Isomorphism/LogSquared/FrameRAM/NumberedSolver.lean) and [coordinate recovery](Isomorphism/LogSquared/CoordinateRAM/PointRankRender.lean) provide the data needed by the [graph controller](Isomorphism/LogSquared/GraphRAM/Installed.lean). The [family estimates](Integration/LogSquared/Heavy.lean) and the string provider meet in [Main](Integration/LogSquared/Main.lean). The [recovery theorem](Isomorphism/Recovery/Install.lean) uses one comparison of the pair and two square tables of prescribed-image trials. In [each table](GIReduce/Graph/Recovery/Square.lean), the upper triangle gives representatives for a [stabilizer chain](GITheory/Graph/Recovery/Chain.lean). A failed test supplies the identity. Because the trials act on the entire graph, they also recover exchanges of isomorphic components. The [bit program](GIMachine/Graph/Recovery/Assemble.lean) pays for all three computations and the output.

A separate program handles [explicit actions](GIReduce/LogSquared/Explicit/Program.lean). For a permutation section $L/D$, only $L/D$ carries the composition-factor promise. Intersection, compatible tables and strings all return the full preimage of the solution set. The [vector interface](Isomorphism/LogSquared/LeafRAM/AllVectors.lean) works on a settled homogeneous leaf at each fixed slot exponent before the [source estimate](Isomorphism/LogSquared/LeafRAM/SourceWidth.lean). It accepts both zero and nonzero vectors. These services can be used independently of the graph theorem.

## Comparison with the paper

M5 proves the running time and the full output of [Theorem 1](../Paper/main.pdf#page=13). It takes the covering direction of the classification as an explicit premise. The paper invokes the classification in the group theory. Its intermediate lemmas and the formal declarations need not correspond one to one.

| Question | Paper | M5 |
| --- | --- | --- |
| How small is the next faithful action? | [Chapter 12](../Paper/chapters/12-intersection.tex) cuts at $\sqrt{s}$ and groups terminal labels by parent. The [linear estimate](../Paper/main.pdf#page=164) follows by one application of Lemma 12.6. | The [square-root cut](Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::prop::pass) bounds the logarithmic order $\ell$ of the intermediate quotient. The [second pass](GITheory/Bound/LogSquared/TwoPass.lean#L41) is linear in $1+\ell$. |
| Which calls recur? | The test in Chapter 12 is $v^4\le s^3$ for child degree $v$ and parent degree $s$. | The [same test](GITheory/Bound/LogSquared/Candidate.lean) separates continuing calls from direct solutions. The [tree bound](GIReduce/Bound/LogSquared/Accounting.lean) counts repeated calls with multiplicity. |
| Where does the string algorithm come from? | [Proposition 4.15](../Paper/chapters/04-finite-groups.tex) invokes a string isomorphism theorem. | A [checked interface](Integration/LogSquared/StringInterface.lean) connects the upstream program to the [simulation](GIMachine/Window/LogSquared/Simulate.lean). No algorithmic premise appears in the graph theorem. |
| How are both groups recovered? | [Proposition 3.17](../Paper/chapters/03-graph-reduction.tex) groups connected components by type and constructs exchanges of equal copies. | Whole-graph [prescribed images](GIReduce/Graph/Recovery/Square.lean) yield representatives along a [stabilizer chain](GITheory/Graph/Recovery/Chain.lean), even when the two graphs fail to match. |
| How is bit cost checked? | [Chapter 2](../Paper/chapters/02-computation.tex) fixes the encoding and the cost model. Each reduction bounds its own work. | The [second interpreter](Isomorphism/LogSquared/Recount.lean) counts transitions, reads, writes and address bits separately. The [audit](Verification/M5Audit.lean) checks the same program with both counts and charges the complete input and output. |

In the paper, [Lemma 12.5](../Paper/main.pdf#page=162) bounds both the size of each terminal block and the number of parents of nonroot leaves by $\sqrt{s}$. The [second localization](../Paper/main.pdf#page=163) gives a square-root bound on the new degree up to short factors. Applied to the quadratic estimate of [Proposition 12.4](../Paper/main.pdf#page=161), this yields linear dependence on $1+\ell$.

For the [implemented second pass](GIReduce/Bound/LogSquared/Wide/Passes.lean#L25), the [one-coordinate presentation](GIReduce/Bound/Ordinary/Trivial.lean) has trivial top action. The [degree calculation](GIReduce/Bound/LogSquared/Wide/Domains.lean#L42) gives the linear dependence on $1+\ell$ directly. The [outline archived with M5](Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::lem::trivial) derives a linear estimate another way. It expands the $2/3$ reduction twice, bringing the exponent of $1+\ell$ down to $2(2/3)^2=8/9$. The number of calls in this variant may depend polynomially on the degree of the presenting action. All three arguments give the same final time bound.

## Dependency graph

The [interactive graph](dependencies.html#proof/Main) has one card per selected module and a separate import view. Arrows run from prerequisites to results. An import path records availability. The [proof-term checks](Verification/M5Replay.lean) inspect selected references inside each declaration. The [path table](Logs/M5-Paths.log) follows references across modules, starting from nine public results. The [outline index](Verification/pp.tsv) records correspondences to individual arguments, including alternatives that are outside the final route. For instance, the stages in chapters 8–10 of the outline have no direct declaration links in this index. The Lean program uses [the fixed partition](Isomorphism/LogSquared/PartitionRAM/Install.lean) and [the charged expansion tree](GIReduce/Bound/LogSquared/Accounting.lean). The number of linked entries measures navigation coverage.

```mermaid
flowchart BT
  GIModel --> GIReduce
  GITheory --> GIReduce
  GIModel --> GIMachine
  GIReduce --> Isomorphism
  GIMachine --> Isomorphism
  Isomorphism --> Integration
  Integration --> Verification
```

## Verification

| Record | What it establishes |
| --- | --- |
| [Summary](Logs/M5-Summary.json) · [Original run](Logs/M5-README.md) | Toolchain, source inventories, replay totals and the trust boundary. |
| [Axioms](Logs/M5-Axioms.log) · [Signatures](Verification/M5Audit.lean) | Transitive axiom reports and the precise theorem types. A mathematical hypothesis appears in the theorem type. |
| [Project replay](Logs/M5-Replay.log) · [Compiler and graph libraries](Logs/M5-source-kernel.log) · [String solver](Logs/M5-solver-kernel.log) | Kernel checks on the stored Lean declarations. |
| [Source hashes](Logs/M5-sources.tsv) · [Adapter](Integration/LogSquared/module_adapter.py) | Original files and their checked module-mode copies. The graph theorem and the string solver meet in the isolated build. |

### Check the archive

From the repository root on Linux, with Python 3.11 or later and GNU `sha256sum`, run

```sh
cd Lean-M5
python3 Verification/verify-m5
```

This offline check compares the records with the 18,116 original sources, regenerates the module-mode versions in memory and checks their hashes and imports. It also checks the 70 axiom reports, the pinned local libraries and the proof graph. A successful run ends with `M5 sources and records agree.` It does not execute Lean. The released [outline](Pseudo-Proofs/README.md) is indexed by `Verification/pp.tsv`. Use `Verification/status` to regenerate the offline viewer after editing it.

The [last compilation](Logs/M5-success.json) reused 18,094 checked products. The [project](Logs/M5-Replay.log), [bundled sources](Logs/M5-source-kernel.log) and [upstream solver](Logs/M5-solver-kernel.log) have separate kernel records. The [record of the original run](Logs/M5-README.md) describes how to check these against the original products. Its local archive paths refer to that run. This directory contains the M5 sources and all 30 M5 record files, without the compiled libraries.

### Run Lean

The [joint audit](Verification/M5Audit.lean) links the actual string solver. The default Lake targets cover the compact libraries only. For the joint audit use Linux x86-64, Elan, the [pinned Lean 4.36.0 toolchain](lean-toolchain), the [pinned packages](lake-manifest.json) and a working `systemd-run --user` session for the [memory guard](Verification/guard).

Set `M5_NATIVE` to the absolute path of a directory containing compiled `CFSG`, `Certificates`, `TauCeti`, `Maroti` and `Workspace` libraries. See [preparing the libraries](#preparing-the-libraries) below. From `Lean-M5`, run

```sh
lake exe cache get
Integration/LogSquared/check-m5 "$M5_NATIVE" --work .lake/m5 --jobs 2 --resume --replay
```

The [driver](Integration/LogSquared/check-m5) compiles the import closure of `Verification.M5Audit` in a separate tree. It builds the bundled `GraphIso` and `Workspace.Turing` sources and replays the 17,796 project modules. The compact project's compiled modules are excluded from the search path. Repeat the command to resume an interrupted check. Use a fresh working directory when changing library paths or toolchains.

To inspect the printed statements and run the checks on proof references, continue from the same directory.

```sh
work=.lake/m5
lean="$(cat "$work/lean")"
GI_GIB=12 Verification/guard env LEAN_PATH="$(cat "$work/search")" \
  "$lean" -j2 -s131072 -DwarningAsError=true Verification/M5Interface.lean
GI_GIB=4 Verification/guard "$lean" -j2 -s131072 -DwarningAsError=true \
  --run Verification/M5Paths.lean "$work/lib" "$work/modules.txt"
```

Compare the output with [M5-Interface.log](Logs/M5-Interface.log) and [M5-Paths.log](Logs/M5-Paths.log). The theorem type contains `(h : GI.CFSG)`. The ordinary Lean axioms reported for it are `propext`, `Classical.choice` and `Quot.sound`. The mathematical premise is a parameter of the theorem and does not appear among these axioms.

To replay the 320 bundled modules separately, run

```sh
python3 -B Verification/m5_dependencies.py source --work .lake/m5 \
  --evidence .lake/m5-evidence --gib 8 --mb 270 --resume
```

The [solver replay](Logs/M5-solver-kernel.json) covers another 2,453 modules. Reproducing the original checks on solver products and library archives requires the matching input files listed in the [evidence guide](Logs/M5-README.md#incremental-verification). The archive comparison for CFSG, Certificates and TauCeti establishes byte identity with the recorded library products. It does not discharge `GI.CFSG`.

### Preparing the libraries

The joint build follows [GraphIsomorphismLog2 at `e8619b6f`](https://github.com/mahdi-jfri/GraphIsomorphismLog2/tree/e8619b6f6d1ec3be87b79aa1de09359e856e51aa). Its [Lake manifest](https://github.com/mahdi-jfri/GraphIsomorphismLog2/blob/e8619b6f6d1ec3be87b79aa1de09359e856e51aa/lake-manifest.json) pins Mathlib, TauCeti, CFSG and Maroti. The small catalogue in [External/cfsg](External/cfsg/README.md) serves the compact build. The native solver requires the full libraries from the upstream manifest.

In a separate checkout of that revision, apply [FreshHier.patch](Integration/LogSquared/FreshHier.patch) to `Workspace/Impl/FreshHier.lean`. This changes the arithmetic proof of one estimate. Follow the upstream [Linux build instructions](https://github.com/mahdi-jfri/GraphIsomorphismLog2/blob/e8619b6f6d1ec3be87b79aa1de09359e856e51aa/README.md#building), including the memory-map requirement, targeting `lake build +Workspace.Degree.StringFinal`. Keep the private, server and compiler products alongside the `.olean` files. Rebuilding from source may yield different product hashes.

For a standard Lake layout, set `HJ` to the absolute path of that build. From `Lean-M5`, create a new library directory once, keeping the upstream build in place.

```sh
export M5_NATIVE="$PWD/.lake/m5-native/lib"
mkdir -p "$M5_NATIVE"
packages="$HJ/.lake/packages"
ln -s "$packages/cfsg/.lake/build/lib/lean/CFSG" "$M5_NATIVE/CFSG"
ln -s "$packages/cfsg/.lake/build/lib/lean/Certificates" "$M5_NATIVE/Certificates"
ln -s "$packages/TauCeti/.lake/build/lib/lean/TauCeti" "$M5_NATIVE/TauCeti"
ln -s "$packages/MarotiOrdersOfPrimitiveGroups/.lake/build/lib/lean/Maroti" "$M5_NATIVE/Maroti"
ln -s "$HJ/.lake/build/lib/lean/Workspace" "$M5_NATIVE/Workspace"
test -f "$M5_NATIVE/Workspace/Degree/StringFinal.olean"
```

The [source revisions and patch hashes](Logs/M5-solver.json) identify the recorded solver inputs. The theorem proves existence of a finite program with a worst-case bit bound. Lean build time measures the checking process.
