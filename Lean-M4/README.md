# Graph Isomorphism at Bounded Maximum Degree is FPT

[Joint theorem](Isomorphism/SingleExponential/OfCFSG.lean#L61) · [Hypothesis](#the-classification-hypothesis) · [Interactive graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M4/dependencies.html#proof/Main) · [Proof map](PLAN-M4.md) · [Proof outline](Pseudo-Proofs/README.md) · [Verification](#verification) · [Verification record](Logs/README.md) · [AxiomMath integration](Integration/CFSG/README.md)

**Milestone 4 was verified on [19 December 2026](Logs/README.md).** Assume [`GI.CFSG`](GITheory/FPT/Classification.lean#L20), the covering direction of the classification of finite simple groups in the models specified below. A **single deterministic bit RAM program** then decides isomorphism for two simple undirected graphs on $n$ vertices of maximum degree at most $d$. It returns an isomorphism whenever one exists. Its running time satisfies

$$
T(n,d) \le 2^{a d}(n+2)^b .
$$

The program and the natural numbers $a,b$ are fixed before $n,d$, the graphs and their input presentations. The [joint theorem](Isomorphism/SingleExponential/OfCFSG.lean) has only the one mathematical premise stated above.

| Result | Status | What Lean checks |
| --- | :---: | --- |
| [M4 · Single-exponential bound](Isomorphism/SingleExponential/OfCFSG.lean#L61) | 🟡 | `GI.single_exponential_joint_of_cfsg` supplies one program for both specifications under `GI.CFSG`. |
| [Factor](GIModel/SingleExponential.lean) | 🟢 | `GI.single_exponential_factor` proves positivity and primitive recursiveness of the degree factor for each $a$. |
| [Interpreter equivalence](Isomorphism/SingleExponential/Evaluator.lean) | 🟢 | `GI.SingleExponentialEvaluator.pointwise_iff` fixes the program and the two exponents. |
| [Subspace algorithm](Isomorphism/SingleExponential/Projection/Installed.lean) | 🟢 | `GI.SingleExponential.installedSolver_physical` implements the comparison with its time and output guarantees. |
| [Corollaries](Isomorphism/SingleExponential/Consequences.lean) | 🟡 | The M4 program also meets the M3 bound and takes polynomial time for $d\le K\lceil\log_2(n+2)\rceil$ at every fixed $K$. |
| [Earlier results](Isomorphism/Enumeration/OfCFSG.lean) | 🟡 | The separate enumeration, [quartic](Isomorphism/Quartic/OfCFSG.lean) and [FPT](Isomorphism/FPT.lean) proofs remain available. |
| [Full classification build](Integration/CFSG/README.md#full-classification-build) | 🩶 | The compact build checks the provider interfaces. Connecting the full upstream proof is separate. |
| [Complete output](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::linear) | 🩶 | The longer answer in the outline includes a generating set for each automorphism group. M4 verifies the decision and a witness. |

Green denotes a closed theorem, yellow a verified implication and gray an open task. The [M4 outline](Pseudo-Proofs/README.md) follows the single-exponential argument. The [paper](../Paper/main.pdf) also gives the smaller degree factor $d^{O(\log d)}$ for $d\ge 1$. The Lean theorem here concerns decision and a witness at the single-exponential bound.

## One program, two specifications

The first clause of [`GI.single_exponential_joint_of_cfsg`](Isomorphism/SingleExponential/OfCFSG.lean) can also be used separately. Here is the corresponding declaration in namespace `GI`.

```lean
theorem single_exponential_explicit_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)
```

A [valid encoding](GIModel/Encoding.lean) consists of two adjacency lists on `Fin n`. Every neighbor occurs exactly once per row, in any order. The same statement covers disconnected graphs, edgeless graphs and $n=0$. The common bound $d$ may exceed the actual maximum degree and is absent from the input.

The [second clause](Isomorphism/SingleExponential/OfCFSG.lean) starts from the two families of rows, builds the [input word](Isomorphism/Enumeration/Evaluator.lean) and sets $d$ to the largest row length across both graphs. It runs the interpreter from register zero, with every other register empty and memory initially zero. With $w$ the input and $c$ the sum of transition costs, the returned state satisfies

$$
|w|+c+|\mathrm{reg}_1| \le 2^{a d}(n+2)^b .
$$

| Observable | Specification |
| --- | --- |
| Failure of isomorphism | Register one contains the single bit `false` and **every** permutation fails to preserve adjacency in both directions. |
| Isomorphism | Register one begins with `true` and encodes the images of a permutation $\sigma$ satisfying $G(i,j)\leftrightarrow H(\sigma i,\sigma j)$ for every pair $i,j$. |
| Time | [`RAM.run`](GIModel/Program.lean) must halt within the supplied fuel. The program cannot read the fuel. A memory access costs the address length plus two. The time inequality separately accounts for input and output. |
| Uniformity | The [joint audit](Verification/SingleExponentialOfCFSGAudit.lean) checks that the program and both exponents are bound once, outside both clauses. |

The [single-exponential interface](GIModel/SingleExponential.lean) uses [`GI.Answers`](GIModel/MainStatements.lean). The [literal statement](Verification/SingleExponentialOfCFSGAudit.lean) expands the graph conditions, answer and charge. The [budget audit](Verification/SingleExponentialBudgetAudit.lean) checks the input quantifiers and zero-degree cases. The [instance audit](Verification/SingleExponentialInstancesAudit.lean) constructs valid encodings for every graph pair. It also derives exact positive and negative words for a common program satisfying the uniform bound.

The instruction set has finite syntax. The [finite storage audit](Verification/FiniteRAMAudit.lean) and the [control audit](Verification/ControlRAMAudit.lean) explain the realizations of the register file, bit memory and control stack. The result is an existence theorem. Executable extraction and numerical values for the exponents are outside its scope.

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

### Connecting the AxiomMath catalogue

The [family proof](GITheory/FPT/Factors.lean) derives `GI.CFSG.Factors` from the displayed hypothesis. The [catalogue proof](GITheory/FPT/Blueprint.lean) derives the same internal estimates from the three statements below. A [separate application test](Verification/SingleExponentialOfCFSGAudit.lean) feeds those estimates to the M4 algorithm. The three statements are absent from the main theorem.

| Input to the [catalogue route](GITheory/FPT/Blueprint.lean) | Exact scope |
| --- | --- |
| [Coverage](Verification/SingleExponentialOfCFSGAudit.lean) | Every finite simple group belongs to `CFSG.Blueprint.Catalog`. |
| [Sporadic identification](Verification/SingleExponentialOfCFSGAudit.lean) | For each of the 26 names, the native carrier is isomorphic to the group defined by its Tau Ceti presentation. |
| [Schreier property](Verification/SingleExponentialOfCFSGAudit.lean) | For a nonabelian finite simple group in the catalogue, automorphisms modulo inner automorphisms form a solvable group. |

The comparisons for [small Ree](GITheory/Group/Classification/Bridge/Exceptional/G2/Fixed.lean) and [large Ree](GITheory/Group/Classification/Bridge/ReeF4/Large.lean) groups construct the needed rank-one maps. The [matrix estimate](GITheory/Group/Classification/Bridge/Exceptional/AmbientRee.lean) also covers the Tits case. The compact project imports [catalogue definitions](External/cfsg/README.md). The [integration directory](Integration/CFSG/README.md) separates the test of the provider interfaces from the optional build of the classification proofs.

## Proof structure

The exponent of $n$ must remain absolute. For instance, paying $g(d)$ at each of $\log_2 n$ recursive levels could cost $n^{\log_2 g(d)}$. The argument first controls the combined work of the recursion, then bounds the complete run of the installed routines.

| Library | Role |
| --- | --- |
| [GIModel](GIModel/SingleExponential.lean) | Defines the graphs, encoding, output witness, bit RAM and uniform budget. |
| [GITheory](GITheory/FPT/Classification.lean) | Derives group estimates from the specified families, using [Tau Ceti](External/tau-ceti/README.md) for the sporadic presentations. |
| [GIReduce](GIReduce.lean) | Reduces graph and group problems to smaller requests and bounds their total cost. [GraphIso](External/graph-iso-lean/README.md) supplies selected group-theoretic results. |
| [GIMachine](GIMachine/Execution.lean) | Implements the operations and [accounts for the cost of calls](GIMachine/Link.lean). |
| [Isomorphism](Isomorphism/SingleExponential/OfCFSG.lean) | Installs the routines, obtains a single program, normalizes its cost and derives the interpreter statement. |

### Where the degree enters

A scan of all permutations of $D$ letters can cost $D!$. The M4 proof uses the structure of the action to reduce the expensive comparisons to [subspace transport](Pseudo-Proofs/6_auxiliary/18_algorithm.md). The [synchronization step](Isomorphism/SingleExponential/Projection/Synchronization.lean) handles a small root and a large level separately. The [installed engine](Isomorphism/SingleExponential/Projection/Installed.lean) fixes both procedures and their proofs before the classification hypothesis is used. Its internal exponent `batchRate` bounds work inside a batch. The exponents in the graph theorem also account for the reduction and the machine implementation.

For the internal degree $D=\max(5,\delta)$, put $r_D=\lceil\log_2(D+2)\rceil$. The [two scales](GITheory/Bound/SingleExponential/Scale.lean) are $2^{r_D^2}$ for short requests and $2^D$ for local work. The first is bounded by the 64th power of the second. The [tree estimate](GITheory/Bound/SingleExponential/Tree.lean) counts the actual visits separately so that the factor $2^{O(D)}$ is paid once for the whole tree. The [ordinary frames](Isomorphism/SingleExponential/Ordinary/Implementation.lean), [table calls](Isomorphism/SingleExponential/Tables/Prices.lean) and [affine transport](Isomorphism/SingleExponential/Affine/Install.lean) are priced at their implemented operations.

The [graph controller](Isomorphism/SingleExponential/Controller.lean) measures the largest row length $\delta$. Raising it to $D$ costs at most a factor $2^{5a}$ relative to any bound $d\ge\delta$. The [normalization](Isomorphism/SingleExponential/Budget.lean) absorbs a fixed multiplier $C$ by adding $\lceil\log_2 C\rceil$ to the polynomial exponent. This works even at $n=d=0$.

### Dependency graph

Each card is reachable from the joint theorem alone. Arrows point from each prerequisite to its result. The [path audit](Verification/SingleExponentialRouteAudit.lean) follows Lean dependencies and checks where the classification supplies the explicit factor premise of a general result. The [interactive graph](dependencies.html#proof/Main) opens on the current proof. Its imports view follows the actual Lean source dependencies. Each proof card links to the corresponding [outline](Pseudo-Proofs/README.md). Use `Verification/status` to refresh the graph or `Verification/status --build` to check its named sources first.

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
| [Current proof](dependencies.html#proof/Main) | 42 | 58 | 31 | 10 | 1 |

The [imports view](dependencies.html#imports/GIModel.SingleExponential) has build evidence for 10,675 of 10,675 modules in the current source closure. A checked module may contain an implication with an open premise. Last refreshed 2026-12-19 08:25 UTC.
<!-- /progress:fpt -->

## Verification

This directory is the Lake package. It pins [Lean 4.36.0](lean-toolchain) and [Mathlib `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) in the [manifest](lake-manifest.json). Checking M4 requires no external classification checkout or AI service.

### Inspect the theorem

Start at the repository root. With Elan installed, run

```sh
cd Lean-M4
lake exe cache get
LEAN_NUM_THREADS=2 lake --wfail build Isomorphism.SingleExponential.OfCFSG
lake env lean -j2 -DwarningAsError=true --stdin <<'LEAN'
import Isomorphism.SingleExponential.OfCFSG
#check GI.single_exponential_joint_of_cfsg
#print GI.CFSG
#print axioms GI.single_exponential_joint_of_cfsg
LEAN
```

Compare the [expected output](Verification/Expected.log). The first line contains `(h : GI.CFSG)`. Both clauses follow the same `∃ p a b`. The final line lists `propext`, `Classical.choice` and `Quot.sound`. The premise appears in the type, so checking the axiom list alone would miss it.

### Check this distribution

From `Lean-M4/`, verify the published sources and records with Python 3.11 or later.

```sh
python3 -B Verification/check-release
```

The [integrity check](Verification/check-release) compares all 11,870 Lean files with the original input and evidence manifests. They comprise 11,370 library modules, 495 audits, three integration sources, an independent signature check and a replay program. It also checks the [bundled outline](Pseudo-Proofs/README.md), the [per-module compilation records](Logs/M4-Compilation.tsv) and the [individual audit reports](Verification/logs/). It works without Lean or compiled objects. The [verification record](Logs/README.md) explains the path changes in this distribution.

### Reproduce the checks

On Linux with a systemd user session and cgroup v2, run these commands in `Lean-M4/` after obtaining the Mathlib cache. Use a fresh checkout for a build without existing project artifacts.

```sh
Verification/build --plan --size 320 --threads 2
GI_GIB=12 Verification/build --size 320 --threads 2
GI_GIB=12 Verification/check --active
GI_GIB=8 Verification/guard lake env lean -j2 -DwarningAsError=true Logs/M4-Signature.lean
GI_GIB=8 Verification/guard lake env python3 -B Logs/M4Controls.py
GI_GIB=12 Verification/guard lake env lean -j2 --run Logs/M4Replay.lean
```

The [builder](Verification/build) reuses completed targets. The [guard](Verification/guard) admits up to four jobs, caps each at 12 GiB or less and reserves 12 GiB for the host. The limit is 20 minutes per batch and 45 minutes for the exact kernel replay command above. On slower hosts reduce `--size` and rerun the builder to continue from the existing objects.

The [audit suite](Verification/check) checks the local outline index, pinned dependencies, library roots, provider interfaces and all [495 audits](Verification/active-audits.txt). New reports go to `.lake/verification/`. The archived reports remain unchanged. After a full check, `Verification/status` regenerates the [local graph](dependencies.html#proof/Main) from the recorded build. The optional `node Logs/M4Graph.cjs` checks the layout and reachability without opening a browser.

### Verification record

| Evidence | Scope |
| --- | --- |
| [Clean build](Logs/M4-Build.log) and [object comparison](Logs/M4-Comparison.log) | All 11,370 modules compiled from source. All 12,068 current object files and parts matched the earlier local build. |
| [Verification log](Logs/M4-Check.log) and [audit results](Logs/M4-Audits.tsv) | All 495 audits passed. See the [literal statement](Verification/logs/SingleExponentialOfCFSGAudit.log), [examples](Verification/logs/SingleExponentialInstancesAudit.log) and [dependency traversal](Logs/M4-Dependencies.log). |
| [Exact signature](Logs/M4-Signature.log) and [controls](Logs/M4-Controls.log) | The full statement and universe parameters agree. Lean rejected 34 changed signatures at the attempted application. |
| [Kernel replay](Logs/M4-Replay.log) | The replay checked all 132,413 theorem bodies. The 701 unsafe or partial entries skipped by standard replay were all non-theorems and do not occur in the joint theorem's dependency closure. |
| [Outline index](Verification/pp.tsv) | `Verification/coverage --check` verifies the bundled references. `Verification/coverage --compare ../Pseudo-Proofs` compares the labels with the paper outline. Shared labels alone do not establish equivalent statements. |

The [M1](../Lean-M1/README.md), [M2](../Lean-M2/README.md) and [M3](../Lean-M3/README.md) directories preserve the earlier results.
