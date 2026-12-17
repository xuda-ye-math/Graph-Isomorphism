# Graph Isomorphism at Bounded Maximum Degree is FPT

[Joint theorem](Isomorphism/Enumeration/OfCFSG.lean#L60) · [Hypothesis](#the-classification-hypothesis) · [Interactive graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M3/dependencies.html#proof/Main) · [Proof plan](PLAN-M3.md) · [Paper outline](../Pseudo-Proofs/README.md) · [Verification](#verification) · [M3 logs](Logs/README.md) · [AxiomMath integration](Integration/CFSG/README.md)

**Milestone 3 was completed on [17 December 2026](Logs/README.md).** Assume [`GI.CFSG`](GITheory/FPT/Classification.lean#L20), the covering direction of the classification of finite simple groups in the models specified below. A **single deterministic bit RAM program** then decides isomorphism for two simple undirected graphs on $n$ vertices of maximum degree at most $d$. It returns an isomorphism whenever one exists. Its running time satisfies

$$
T(n,d) \le 2^{a d\lceil\log_2(d+2)\rceil}(n+2)^b .
$$

The program and the natural numbers $a,b$ are fixed before $n,d$, the graphs and their input presentations. The [joint theorem](Isomorphism/Enumeration/OfCFSG.lean) has only the one mathematical premise stated above.

| Result | Status | What Lean checks |
| --- | :---: | --- |
| [M3 · Enumeration bound](Isomorphism/Enumeration/OfCFSG.lean) | 🟡 | `GI.enumeration_joint_of_cfsg` takes only `GI.CFSG` and supplies one program for both specifications. |
| [Degree coefficient](GIModel/EnumerationFactor.lean) | 🟢 | `GI.enumeration_factor` proves positivity and primitive recursiveness for every $a$. |
| [Interpreter equivalence](Isomorphism/Enumeration/Evaluator.lean) | 🟢 | `GI.EnumerationEvaluator.pointwise_iff` works for each fixed program and pair of exponents. |
| [Catalogue application](Isomorphism/Enumeration/Catalogue.lean) | 🟡 | An alternative implication uses three explicit statements in the AxiomMath models. |
| [Quartic consequence](Isomorphism/Quartic/OfCFSG.lean) and [FPT](Isomorphism/FPT.lean) | 🟡 | The same classification implies both earlier results through the new program. |
| [Full classification build](Integration/CFSG/README.md#full-classification-build) | 🩶 | The compact build checks the three provider interfaces. Connecting the full upstream proof is separate. |
| [Complete output](../Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::first) | 🩶 | The longer answer in the outline includes two generating lists. The audited answer is a negative bit or a permutation. |

Green denotes a closed theorem, yellow a verified implication, and gray an open task. The degree factor matches the enumeration stage of [Theorem 12.11](../Paper/main.pdf#page=203) for the decision and witness problem. The paper also returns generators of both full automorphism groups and later improves the degree factor to $2^{O(d)}$ and then $d^{O(\log d)}$. Those conclusions remain to be formalized.

## One program, two specifications

The first clause of [`GI.enumeration_joint_of_cfsg`](Isomorphism/Enumeration/OfCFSG.lean) can also be used separately. Here is the corresponding declaration in namespace `GI`.

```lean
theorem enumeration_explicit_of_cfsg (h : CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b)
```

A [valid encoding](GIModel/Encoding.lean) consists of two adjacency lists on `Fin n`. Every neighbor occurs exactly once per row, in any order. The same statement covers disconnected graphs, edgeless graphs and $n=0$. The common bound $d$ may exceed the actual maximum degree and is absent from the input.

The [second clause](Isomorphism/Enumeration/OfCFSG.lean) starts from the two families of rows, builds the [input word](Isomorphism/Enumeration/Evaluator.lean) and sets $d$ to the largest row length across both graphs. It runs the interpreter from register zero, with every other register empty and memory initially zero. With $w$ the input and $c$ the sum of transition costs, the returned state satisfies

$$
|w|+c+|\mathrm{reg}_1| \le 2^{a d\lceil\log_2(d+2)\rceil}(n+2)^b .
$$

| Observable | Specification |
| --- | --- |
| Failure of isomorphism | Register one contains the single bit `false` and **every** permutation fails to preserve adjacency in both directions. |
| Isomorphism | Register one begins with `true` and encodes the images of a permutation $\sigma$ satisfying $G(i,j)\leftrightarrow H(\sigma i,\sigma j)$ for every pair $i,j$. |
| Time | [`RAM.run`](GIModel/Program.lean) must halt within the supplied fuel. The program cannot read the fuel. A memory access costs the address length plus two. The time inequality separately accounts for input and output. |
| Uniformity | The [joint audit](Verification/EnumerationJointCatalogueAudit.lean) checks that the program and both exponents are bound once, outside both clauses. |

The [enumeration interface](GIModel/Enumeration.lean) uses [`GI.Answers`](GIModel/MainStatements.lean). The [literal statement](Verification/EnumerationOfCFSGAudit.lean) expands the graph conditions, answer and charge. The [budget audit](Verification/EnumerationBudgetAudit.lean) checks the input quantifiers and zero-degree cases.

The instruction set has finite syntax. The [finite storage audit](Verification/FiniteRAMAudit.lean) and the [control audit](Verification/ControlRAMAudit.lean) explain the realizations of the register file, bit memory and control stack. The result proves the existence of a program. It supplies neither an extracted executable nor numerical values of the exponents.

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

The [expanded statement](Verification/CFSGAudit.lean) unfolds the fields, classical groups, exceptional constructions, central maps and [26 sporadic presentations](External/tau-ceti/README.md). Lean checks the expansion by definitional equality. The premise makes no assertion about graph algorithms, recognition, generator counts, orders or costs. For instance, the [sporadic estimate](GITheory/FPT/Sporadic.lean) comes from a maximum over the fixed index type. The [automorphism](GITheory/FPT/Estimates.lean) and [outer action estimates](GITheory/FPT/Height.lean) are derived within the proof.

### A second route through AxiomMath

The [local proof](GITheory/FPT/Factors.lean) and the [catalogue proof](GITheory/FPT/Blueprint.lean) both derive `GI.CFSG.Factors`. This internal statement is where the graph argument begins. The two routes supply it independently. The main theorem has no catalogue inputs.

| Input to the [catalogue route](Isomorphism/Enumeration/Catalogue.lean) | Exact scope |
| --- | --- |
| [Coverage](Isomorphism/Enumeration/Catalogue.lean) | Every finite simple group belongs to `CFSG.Blueprint.Catalog`. |
| [Sporadic identification](Isomorphism/Enumeration/Catalogue.lean) | For each of the 26 names, the native carrier is isomorphic to the group defined by its Tau Ceti presentation. |
| [Schreier property](Isomorphism/Enumeration/Catalogue.lean) | For a nonabelian finite simple group in the catalogue, automorphisms modulo inner automorphisms form a solvable group. |

The comparisons for [small Ree](GITheory/Group/Classification/Bridge/Exceptional/G2/Fixed.lean) and [large Ree](GITheory/Group/Classification/Bridge/ReeF4/Large.lean) groups construct the needed rank-one maps. The [matrix estimate](GITheory/Group/Classification/Bridge/Exceptional/AmbientRee.lean) also covers the Tits case. The compact project imports [catalogue definitions](External/cfsg/README.md). The [integration directory](Integration/CFSG/README.md) separates the test of the provider interfaces from the optional build of the classification proofs.

## Proof structure

The exponent of $n$ must remain absolute. For instance, paying $g(d)$ at each of $\log_2 n$ recursive levels could cost $n^{\log_2 g(d)}$. The argument first controls the combined work of the recursion, then bounds the complete run of the installed routines.

| Library | Role |
| --- | --- |
| [GIModel](GIModel/Enumeration.lean) | Defines the graphs, encoding, output witness, bit RAM and uniform budget. |
| [GITheory](GITheory/FPT/Classification.lean) | Derives group estimates from the specified families, using [Tau Ceti](External/tau-ceti/README.md) for the sporadic presentations. |
| [GIReduce](GIReduce.lean) | Reduces graph and group problems to smaller requests and bounds their total cost. [GraphIso](External/graph-iso-lean/README.md) supplies selected group-theoretic results. |
| [GIMachine](GIMachine/Execution.lean) | Implements the operations and [accounts for the cost of calls](GIMachine/Link.lean). |
| [Isomorphism](Isomorphism/Enumeration/OfCFSG.lean) | Installs the routines, obtains a single program, normalizes its cost and derives the interpreter statement. |

### Where the degree enters

Write $r_d=\lceil\log_2(d+2)\rceil$, $\mathsf E(d)=d\,r_d$ and $\mathfrak q_d=2^{r_d^2}$, for the [enumeration estimates](../Pseudo-Proofs/2_groups/3_services.md). For $d\ge 5$ the [scale comparisons](GITheory/Bound/Enumeration/Scale.lean) give $\mathfrak q_d\le 2^{\mathsf E(d)}$ and $d!\le 2^{\mathsf E(d)}$. Short requests cost at most a fixed power of $\mathfrak q_d$ times a polynomial in the input size. Local work can use a fixed power of $2^{\mathsf E(d)}$ times a polynomial. The [tree estimate](GITheory/Bound/Enumeration/Tree.lean) accounts for all recursive continuations together.

The [nonprincipal scan](GIReduce/Vector/Homogeneous/Enumeration/Nonprincipal.lean) illustrates how the execution is priced. A reference computation defines the ordered list by a generously bounded search. The program uses an enumeration budget. Equality of the ordered representatives and of [the visits before removing duplicates](GIReduce/Vector/Homogeneous/Enumeration/NonprincipalDirect.lean) lets the proof charge the actual scan. Some implementation modules retain their historical names.

For a chief factor, [the ordered plan](GIReduce/Vector/Homogeneous/Enumeration/Terminal/Chief/Plan.lean) fixes the coordinates. The [label program](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Installed.lean) computes the count and generator images. The [fixed-row program](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Complete.lean) answers a comparison after computing the [column coordinates](Isomorphism/Enumeration/Chief/Columns/Run.lean). The [installation](Isomorphism/Enumeration/Install.lean) combines them with the lifted table solver. The [execution theorem](Isomorphism/Quartic/Model/Reduced/Execution.lean) includes the comparison and attachment programs.

The [graph controller](Isomorphism/Enumeration/Controller.lean) measures the input degree $\delta$. Raising it to $\max(5,\delta)$ costs at most the constant $2^{15a}$ relative to any common bound $d\ge\delta$. The [normalization proof](Isomorphism/Enumeration/Budget.lean) absorbs the remaining multiplier $C$ by increasing $b$ by $\lceil\log_2 C\rceil$. This works at $n=d=0$ as well.

### Dependency graph

Arrows point from each prerequisite to its result. Open the [interactive graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M3/dependencies.html#proof/Main) or the [standalone file](dependencies.html). The proof view gives 36 steps. The imports view follows the actual Lean source dependencies. The graph shows 53 arrows by default and all 63 with **All edges** enabled. The [paper outline](../Pseudo-Proofs/README.md) covers stronger results. Its links identify related mathematics. The [formal theorem](Isomorphism/Enumeration/OfCFSG.lean#L60) determines the exact scope of M3.

<!-- progress:fpt -->
```mermaid
flowchart BT
    GIModel --> GITheory
    TauCeti --> GITheory
    GITheory --> GIReduce
    GraphIso --> GIReduce
    GIReduce --> GIMachine
    GIMachine --> Isomorphism
    classDef local fill:#e1f1ec,stroke:#08685e,color:#173f40
    classDef external fill:#f3f4f6,stroke:#737b89,color:#303846
    class GIModel,GITheory,GIReduce,GIMachine,Isomorphism local
    class GraphIso,TauCeti external
```

| Proof | Steps | Arrows | 🟢 Checked | 🟡 Conditional | 🩶 Hypothesis, open or stale |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Current proof](dependencies.html#proof/Main) | 36 | 63 | 10 | 25 | 1 |

The [imports view](dependencies.html#imports/GIModel.Enumeration) has build evidence for 9,067 of 9,067 modules in the current source closure. A checked module may contain an implication with an open premise. Last refreshed 2026-12-17 06:42 UTC.
<!-- /progress:fpt -->

## Verification

### Check the statement

The project uses [Lean 4.36.0](lean-toolchain) and [Mathlib `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](lake-manifest.json) pins all packages. The conditional proof needs no external CFSG checkout. With Elan installed, start at the repository root. On a fresh checkout the second command fetches the Mathlib cache.

```sh
cd Lean-M3
lake exe cache get
LEAN_NUM_THREADS=2 lake --wfail build \
  Isomorphism.Enumeration.OfCFSG
lake env lean -j2 -DwarningAsError=true \
  --stdin <<'LEAN'
import Isomorphism.Enumeration.OfCFSG
#check GI.enumeration_joint_of_cfsg
#print GI.CFSG
#print axioms GI.enumeration_joint_of_cfsg
LEAN
```

Compare the [expected output](Verification/Expected.log) with your run. The first line includes `(h : GI.CFSG)`. The following existential quantifiers bind the program and both exponents before either specification introduces its inputs. The final command lists `propext`, `Classical.choice` and `Quot.sound`. The classification statement is an explicit argument, so it appears in the theorem type.

### Check the published files

All remaining commands run inside `Lean-M3/`. To compare the files with the saved manifests using Python 3, run

```sh
python3 -B Verification/check-release
```

This [integrity check](Verification/check-release) compares the Lean files, toolchain and package pins, the original [log manifest](Logs/SHA256SUMS), both sets of audit results and the full [report inventory](Verification/Record.sha256). It does not invoke Lean. The 10,269 Lean files comprise 9,788 library modules, 477 audits, three integration files and the replay program. The current proof graph follows 9,067 of these modules.

The [original input list](Logs/M3-Inputs.sha256) retains the directory name `Lean/` and the 78 Markdown files of the outline used during the run. Every Lean source file, including all 477 Lean audits, matches the recorded bytes. The public distribution maps the original `Lean/` prefix to this directory, omits the original outline and three host-specific inventory and backup scripts, and records [five adapted helpers](Verification/Distribution.sha256) for local reports and public navigation. Use `Verification/check-release` here in place of the original host's input checksum command. The [correspondence table](Verification/pp.tsv) preserves the labels used for the audits. The public outline can differ in its labels, hypotheses, output and cost.

### Run the full suite

On Linux with a systemd user session, use the [batch builder](Verification/build) and [active audit suite](Verification/active-audits.txt). After fetching the Mathlib cache, run

```sh
Verification/build --plan --size 320 --threads 2
GI_GIB=12 Verification/build --size 320 --threads 2
GI_GIB=12 Verification/check --active
```

The [memory guard](Verification/guard) reserves 12 GiB for the host and allows up to four jobs. Each job above has a 12 GiB cap and a 20-minute time limit. The builder reuses existing Lake objects. The [verification script](Verification/check) checks the pinned sources, builds all eight library roots with warnings treated as errors, checks the catalogue applications and runs all 477 audits. The two supplementary checks below test the statement and replay the theorem bodies.

```sh
GI_GIB=8 Verification/guard lake env python3 -B Logs/controls.py
GI_GIB=12 Verification/guard lake env lean -j1 -M 10700 -DwarningAsError=true --run Logs/Replay.lean
```

New build and audit reports go under `.lake/verification/`. The published `Logs/` and `Verification/logs/` directories remain intact. Run `Verification/status` after a complete local check to regenerate the graph and the progress table from local build evidence.

### Verification record

| Evidence | What to inspect |
| --- | --- |
| [Clean build](Logs/M3-Build.log) and [module index](Logs/M3-Compilation.tsv) | Every one of the 9,788 modules has a fresh compilation record. The pinned toolchain and installed dependencies were retained. |
| [Audit log](Logs/M3-Check.log) and [per-file results](Logs/M3-Audits.tsv) | All 477 audits passed. Compare the [literal graph and time statement](Verification/logs/EnumerationOfCFSGAudit.log) and the [joint specification](Verification/logs/EnumerationJointCatalogueAudit.log). |
| [Signature tests](Logs/M3-Controls.log) | Lean accepted the requested type and rejected 21 modified signatures. |
| [Kernel replay](Logs/M3-Replay.log) | Lean checked all 113,603 theorem bodies across the eight libraries. Standard replay skipped 650 unsafe or partial non-theorems. |
| [Original record](Logs/README.md) and [raw reports](Verification/logs/) | Both runs, all 32 successful batches, the [initial interrupted attempt](Verification/logs/initial/) and [archive checks](Verification/logs/snapshots/). Paths and timestamps in these records refer to the original machine. |

The [M1](../Lean-M1/README.md) and [M2](../Lean-M2/README.md) directories preserve the earlier results.
