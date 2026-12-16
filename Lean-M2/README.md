# Graph Isomorphism at Bounded Maximum Degree is FPT

[Theorem](Isomorphism/Quartic/OfCFSG.lean#L109) · [Hypothesis](#the-classification-hypothesis) · [Proof graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M2/dependencies.html#quartic/QuarticMain) · [Paper outline](../Pseudo-Proofs/README.md) · [Verification](#verification) · [M2 record](Verification/M2/README.md) · [AxiomMath integration](Integration/CFSG/README.md)

**Milestone 2 was completed on [16 December 2026](Verification/M2/Evidence/ProofRun.log).** Assume [`GI.CFSG`](GITheory/FPT/Classification.lean#L20), the covering direction of the classification of finite simple groups in the models specified below. A **single deterministic bit RAM program** then decides isomorphism for two simple undirected graphs on $n$ vertices of maximum degree at most $d$. It returns an isomorphism whenever one exists. Its running time satisfies

$$
T(n,d) \le 2^{a d^4}(n+2)^b .
$$

The program and the natural numbers $a,b$ are fixed before $n,d$, the graphs and their input presentations. The [joint theorem](Isomorphism/Quartic/OfCFSG.lean#L109) has only the one mathematical premise stated above.

| Result | Status | What Lean checks |
| --- | :---: | --- |
| [M1 · Uniform FPT](Isomorphism/FPT.lean) | 🟡 | `GI.fpt_of_cfsg` gives a positive computable factor $f(d)$ and a polynomial exponent independent of $d$. |
| [M2 · Explicit quartic bound](Isomorphism/Quartic/OfCFSG.lean) | 🟡 | `GI.quartic_joint_of_cfsg` gives the displayed bound for both specifications, with the same program and exponents and only `GI.CFSG` as input. |
| [Equivalence for fixed witnesses](Isomorphism/Quartic/Evaluator.lean) | 🟢 | `GI.QuarticEvaluator.pointwise_iff` relates the graph specification to the interpreter for each fixed $p,a,b$. |
| [Catalogue application](Isomorphism/Quartic/Catalogue.lean) | 🟡 | Three explicit inputs in AxiomMath's models suffice for the same bound. |
| [Full upstream proof](Integration/CFSG/README.md#full-classification-build) | 🩶 | An unconditional result needs the three provider proofs and a check of their application. |

Yellow marks a verified implication with open mathematical inputs. Green marks a closed result and gray an outstanding task. M2 is the conditional milestone. The public paper's single-exponential dependence on $d$ is outside its scope.

## One program, two specifications

The first clause of [`GI.quartic_joint_of_cfsg`](Isomorphism/Quartic/OfCFSG.lean) can also be used separately. Here is the corresponding declaration in namespace `GI`.

```lean
theorem quartic_explicit_of_cfsg (h : CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b)
```

A [valid encoding](GIModel/Encoding.lean) consists of two adjacency lists on `Fin n`. Every neighbor occurs exactly once per row, in any order. The same statement covers disconnected graphs, edgeless graphs and $n=0$. The common bound $d$ may exceed the actual maximum degree and is absent from the input.

The [second clause](Isomorphism/Quartic/OfCFSG.lean#L109) starts from the two families of rows, builds the [input word](Isomorphism/Quartic/Evaluator.lean) and sets $d$ to the largest row length across both graphs. It runs the interpreter from register zero, with every other register empty and memory initially zero. With $w$ the input and $c$ the sum of transition costs, the returned state satisfies

$$
|w|+c+|\mathrm{reg}_1| \le 2^{a d^4}(n+2)^b .
$$

| Observable | Specification |
| --- | --- |
| Failure of isomorphism | Register one contains the single bit `false` and **every** permutation fails to preserve adjacency in both directions. |
| Isomorphism | Register one begins with `true` and encodes the images of a permutation $\sigma$ satisfying $G(i,j)\leftrightarrow H(\sigma i,\sigma j)$ for every pair $i,j$. |
| Time | [`RAM.run`](GIModel/Program.lean) must halt within the supplied fuel. The program cannot read the fuel. A memory access costs the address length plus two. The time inequality separately accounts for input and output. |
| Uniformity | The [joint audit](Verification/JointCatalogueAudit.lean) checks that the program and both exponents are bound once, outside both clauses. |

M2 uses [`Answers`](GIModel/MainStatements.lean) with the [quartic budget](GIModel/Quartic.lean). The separate `GI.UniformGI` in the same file uses the [older $d\log\log(d+4)$ scale](GIModel/Cost.lean) and remains outside this claim.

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

| Input to the [catalogue route](Isomorphism/Quartic/Catalogue.lean) | Exact scope |
| --- | --- |
| [Coverage](dependencies.html#quartic/CatalogueFinite) | Every finite simple group belongs to `CFSG.Blueprint.Catalog`. |
| [Sporadic identification](dependencies.html#quartic/CatalogueSporadic) | For each of the 26 names, the native carrier is isomorphic to the group defined by its Tau Ceti presentation. |
| [Schreier property](dependencies.html#quartic/CatalogueOuter) | For a nonabelian finite simple group in the catalogue, automorphisms modulo inner automorphisms form a solvable group. |

The comparisons for [small Ree](GITheory/Group/Classification/Bridge/Exceptional/G2/Fixed.lean) and [large Ree](GITheory/Group/Classification/Bridge/ReeF4/Large.lean) groups construct the needed rank-one maps. The [matrix estimate](GITheory/Group/Classification/Bridge/Exceptional/AmbientRee.lean) also covers the Tits case. The compact project imports [catalogue definitions](External/cfsg/README.md). The [integration directory](Integration/CFSG/README.md) separates the test of the provider interfaces from the optional build of the classification proofs.

## Proof structure

The exponent of $n$ must remain absolute. For instance, paying $g(d)$ at each of $\log_2 n$ recursive levels could cost $n^{\log_2 g(d)}$. The argument first controls the combined work of the recursion, then bounds the complete run of the installed routines.

| Library | Role |
| --- | --- |
| [GIModel](GIModel/Quartic.lean) | Defines the graphs, encoding, output witness, bit RAM and uniform budget. |
| [GITheory](GITheory/FPT/Classification.lean) | Derives group estimates from the specified families, using [Tau Ceti](External/tau-ceti/README.md) for the sporadic presentations. |
| [GIReduce](GIReduce.lean) | Reduces graph and group problems to smaller requests and bounds their total cost. [GraphIso](External/graph-iso-lean/README.md) supplies selected group-theoretic results. |
| [GIMachine](GIMachine/Execution.lean) | Implements the operations and [accounts for the cost of calls](GIMachine/Link.lean). |
| [Isomorphism](Isomorphism/Quartic/OfCFSG.lean) | Installs the routines, obtains a single program, normalizes its cost and derives the interpreter statement. |

The [execution theorem](Isomorphism/Quartic/Model/Reduced/Execution.lean) isolates the remaining work for fixed labels. The [ordered routine](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Complete.lean) closes that interface. From the internal estimate $C\,2^{a d^4}(n+2)^b$ we increase $b$ by $\lceil\log_2 C\rceil$. Since $n+2\ge 2$, this absorbs $C$ even when $d=0$. The factor $d\mapsto 2^{a d^4}$ is [positive and primitive recursive](Isomorphism/Quartic/OfCFSG.lean). The earlier [FPT interface](GIModel/FPTOfQuartic.lean) retains only computability and positivity of a degree factor.

### Dependency graph

Arrows point from a prerequisite to a result that uses it. The static diagram omits transitive edges and uses gray for external libraries. Open the [interactive graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M2/dependencies.html#quartic/QuarticMain) or download [the standalone HTML file](dependencies.html) to inspect each step. Links to the [paper outline](../Pseudo-Proofs/README.md) point to related topics. The paper proves a stronger degree bound. The [declaration register](Verification/pp.tsv) retains the labels of the quartic outline used in the original audits. A shared label does not certify that the two statements coincide.

<!-- progress:fpt -->
```mermaid
flowchart BT
    CFSG --> GITheory
    GIModel --> GITheory
    GITheory --> GIReduce
    GraphIso --> GIReduce
    GIReduce --> GIMachine
    GIMachine --> Isomorphism
    TauCeti --> CFSG
    classDef local fill:#eef4ff,stroke:#4765ac,color:#1e3974
    classDef external fill:#f3f4f6,stroke:#737b89,color:#303846
    class GIModel,GITheory,GIReduce,GIMachine,Isomorphism local
    class GraphIso,TauCeti,CFSG external
```

| Proof map | Steps | Arrows | 🟢 Checked | 🟡 Conditional | 🩶 Open or stale |
| --- | ---: | ---: | ---: | ---: | ---: |
| [M1 · FPT under GI.CFSG](dependencies.html#proof/Main) | 112 | 204 | 32 | 79 | 1 |
| [M2 · Joint bound under GI.CFSG](dependencies.html#quartic/QuarticMain) | 13 | 14 | 4 | 8 | 1 |
| [RAM run under GI.CFSG](dependencies.html#quartic/QuarticRun) | 14 | 15 | 5 | 8 | 1 |
| [RAM run from three catalogue inputs](dependencies.html#quartic/QuarticCatalogueRun) | 27 | 29 | 15 | 9 | 3 |

Each row counts one result and its supporting steps. The rows overlap. Gray includes explicit hypotheses and missing or stale build evidence.

The [imports view](dependencies.html#imports) shows 9,348 of 9,348 source files with current build evidence. It omits the five project library entry points. Last updated 2026-12-16 16:56 UTC.
<!-- /progress:fpt -->

## Verification

From the repository root, enter `Lean-M2/`. The [toolchain](lean-toolchain) pins **Lean 4.36.0** and the [manifest](lake-manifest.json) pins [Mathlib `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The conditional theorem requires no separate CFSG checkout.

### Check the main theorem

With Elan installed, run the following in a POSIX shell. Use `lake exe cache get` on a fresh checkout. Lake reuses compiled objects on subsequent runs.

```sh
cd Lean-M2
lake exe cache get
LEAN_NUM_THREADS=2 lake --wfail build \
  Isomorphism.Quartic.OfCFSG
lake env lean -j2 -DwarningAsError=true \
  --stdin <<'LEAN'
import Isomorphism.Quartic.OfCFSG
#check GI.quartic_joint_of_cfsg
#print GI.CFSG
#print axioms GI.quartic_joint_of_cfsg
LEAN
```

The [printed type](Verification/M2/Evidence/Statements.log) starts with `(h : GI.CFSG)`. Both clauses share the witnesses `p`, `a` and `b`. The final command reports `propext`, `Classical.choice` and `Quot.sound`. Lean lists ordinary hypotheses in the theorem type, so the axiom list alone cannot establish an unconditional result.

### Check the record or run the full suite

All further commands run inside `Lean-M2/`. To compare the published Lean sources, pins and archived evidence against the [M2 record](Verification/M2/README.md#evidence) without compiling, run `python3 -B Verification/check-release`. This checks file integrity only.

The full suite uses Bash, Python 3.11 or later, `flock` and a Linux systemd user session with memory accounting. After fetching the Mathlib cache, run

```sh
Verification/build --plan
GI_GIB=8 Verification/build --threads 3
GI_GIB=12 Verification/check --active
```

The [batch builder](Verification/build) reuses the Lake cache. The [guard](Verification/guard) limits each job to at most 12 GiB and 20 minutes, reserving 12 GiB for the host. Use `--size 400` for shorter batches on a slower machine. The [suite](Verification/check) checks the sources and external pins, builds all eight libraries with warnings as errors, runs the compact integration test and executes the [470 audits](Verification/active-audits.txt). New reports go to `.lake/verification/`. Run `Verification/status` separately to regenerate the local dependency graph and the table in this README.

See the [replay instructions](Verification/M2/README.md#reproducing-the-checks) for the literal specification tests and kernel replay. The [M1 archive](../Lean-M1/Logs/) records the earlier uniform FPT theorem.
