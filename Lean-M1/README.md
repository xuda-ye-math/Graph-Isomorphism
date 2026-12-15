# Milestone 1 · Graph Isomorphism at Bounded Maximum Degree is FPT

[Main theorem](Isomorphism/FPT.lean) · [Classification hypothesis](GITheory/FPT/Classification.lean) · [Uniform FPT specification](GIModel/FPT.lean) · [Interactive graph](dependencies.html#proof/Main) · [Verification](#verification)

**Milestone 1 (M1) is complete.** Lean verifies that the classification of finite simple groups (CFSG), in the explicit form given below, implies fixed-parameter tractability of graph isomorphism parameterized by maximum degree.

For two simple undirected graphs on $n$ vertices, each of maximum degree at most $d$, a single program decides isomorphism and returns an isomorphism whenever one exists. Its running time is bounded by

$$
f(d) \cdot (n+2)^c,
$$

where $f$ is a positive computable function and $c$ is an absolute constant. The program receives only the encoded graphs. The same program, function and exponent work for all $n$ and $d$.

| Result | Status | Scope |
| --- | :---: | --- |
| [M1 · Uniform FPT](Isomorphism/FPT.lean) | 🟡 | Lean verifies the implication from `GI.CFSG` to `GI.UniformFPTGI`. |
| Unconditional FPT | 🩶 | Proving or eliminating the classification hypothesis remains open in this formalization. |
| [Single-exponential bound](../Paper/main.pdf) | 🩶 | The paper’s stronger $2^{O(d)} n^{O(1)}$ bound is outside M1. |

## The theorem

```lean
theorem GI.fpt_of_cfsg (cfsg : GI.CFSG) : GI.UniformFPTGI
```

The order of the quantifiers in [`GI.UniformFPTGI`](GIModel/FPT.lean) expresses uniformity. In namespace `GI` the definition reads

```lean
def UniformFPTGI : Prop :=
  ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧ (∀ d, 0 < f d) ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (f d * (n + 2) ^ c)
```

* **Inputs.** The graphs have the same vertex set `Fin n`. A [valid adjacency list](GIModel/Encoding.lean) lists each neighbor once, in any order. The theorem includes empty and disconnected graphs. One may take $d$ to be the [larger of the two maximum degrees](GIModel/Graph.lean).
* **Outputs.** A positive answer encodes a permutation that preserves adjacency in both directions. A negative answer rules out every such permutation. The [expanded specification](Verification/FPTAudit.lean) gives both cases explicitly.
* **Cost.** The [deterministic bit RAM](GIModel/Program.lean) charges for input length, execution and output length. A memory access pays for every address bit. The theorem proves the existence of a finite program and a time bound. It does not extract an executable.

## The classification hypothesis

[`GI.CFSG`](GITheory/FPT/Classification.lean) asserts that every finite simple group belongs to at least one of nine families. Overlaps are allowed. The declaration below is in namespace `GI` with `GI.Simple` open.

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

The [expanded classification](Verification/CFSGAudit.lean) spells out the fields, classical groups, exceptional constructions, central maps and presentations. Its equivalence to `GI.CFSG` is checked by definitional equality. The sporadic alternative uses [26 fixed presentations from Tau Ceti](External/tau-ceti/README.md). A classification theorem stated using different group models would need an explicit translation to this coverage statement.

The hypothesis supplies no recognition algorithm, generator bound or running time. For instance, [the sporadic bound](GITheory/FPT/Sporadic.lean) takes a maximum over the fixed list of presentations. The proof derives the required [automorphism estimates](GITheory/FPT/Estimates.lean) and [bounds on outer actions](GITheory/FPT/Height.lean) from the classification.

## Proof structure

The central issue is to keep the exponent of $n$ independent of $d$. For example, a factor of $g(d)$ at each of $\log_2 n$ levels would accumulate to $n^{\log_2 g(d)}$. The proof bounds the work across the entire recursion before converting the result to FPT.

| Library | Role in the proof |
| --- | --- |
| [GIModel](GIModel/FPT.lean) | Defines the decision problem, witness, encoding, machine and uniform time bound. |
| [GITheory](GITheory/FPT/Classification.lean) | Derives the group-theoretic estimates. [TauCeti](External/tau-ceti/README.md) provides the sporadic presentations. |
| [GIReduce](GIReduce.lean) | Reduces graph and group problems to smaller requests and bounds their combined cost. [GraphIso](External/graph-iso-lean/README.md) supplies selected upstream results. |
| [GIMachine](GIMachine/Execution.lean) | Implements the operations on the bit RAM and [accounts for subprogram calls](GIMachine/Link.lean). |
| [Isomorphism](Isomorphism/FPT.lean) | Combines the reductions and implementations into one program with a uniform cost bound. |

The [execution theorem](Isomorphism/Quartic/Model/Reduced/Execution.lean) isolates one last routine for fixed labels. The [final application](Isomorphism/FPT.lean) supplies its [implementation](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Complete.lean). Internally, the proof establishes a [quartic bound](GIModel/Quartic.lean) of the form $C \cdot 2^{a d^4}(n+2)^b$. The [conversion to FPT](GIModel/FPTOfQuartic.lean) proves computability of $d \mapsto C \cdot 2^{a d^4}$ and keeps the same program. The [paper and its proof outline](../Pseudo-Proofs/README.md) pursue the stronger single-exponential bound by a different argument.

### Dependency graph

Arrows run from a prerequisite to a library that uses it. The diagram omits edges implied by longer paths. The two gray boxes are external libraries.

<!-- progress:fpt -->
```mermaid
flowchart BT
    GIModel --> GITheory
    TauCeti --> GITheory
    GITheory --> GIReduce
    GraphIso --> GIReduce
    GIReduce --> GIMachine
    GIMachine --> Isomorphism
    classDef local fill:#eef4ff,stroke:#4765ac,color:#1e3974
    classDef external fill:#f3f4f6,stroke:#737b89,color:#303846
    class GIModel,GITheory,GIReduce,GIMachine,Isomorphism local
    class GraphIso,TauCeti external
```

| Proof map | Steps | Arrows | 🟢 Checked | 🟡 Conditional | 🩶 Open or stale |
| --- | ---: | ---: | ---: | ---: | ---: |
| [FPT](dependencies.html#proof/Main) | 110 | 198 | 32 | 78 | 0 |

The [imports view](dependencies.html#imports) shows 9,301 of 9,301 source files with current build evidence. It omits the five project library entry points. Last updated 2026-12-15 12:44 UTC.
<!-- /progress:fpt -->

Open [dependencies.html](dependencies.html#proof/Main) locally for the full graph. Select a step to see the declaration, source file and supporting results. The Main node links directly to the two propositions in the theorem and the audit that checks its type. The [FPT view](dependencies.html#proof/Main) includes supporting lemmas and related results. The [imports view](dependencies.html#imports) records file imports. The [quartic](dependencies.html#quartic) and [obligations](dependencies.html#obligations) views also cover intermediate and alternative constructions.

## Verification

Run these commands from `Lean-M1/` with Lean **4.37.0**. The [toolchain file](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependency revisions. The first command retrieves Mathlib’s precompiled files. The build checks all seven libraries.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake --wfail build GIModel GITheory GIReduce GIMachine Isomorphism GraphIso TauCeti
```

To inspect the exact statement and its logical dependencies, run

```sh
lake env lean --stdin <<'LEAN'
import Isomorphism.FPT
#check GI.fpt_of_cfsg
#print GI.CFSG
#print GI.UniformFPTGI
#print axioms GI.fpt_of_cfsg
LEAN
```

The theorem has type `GI.CFSG → GI.UniformFPTGI`. The expected logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The classification appears as an explicit argument to the theorem, so it is visible in `#check` and absent from the axiom list.

### Audit suite

The additional checks use Bash, Python 3, `patch` and `sha256sum` on Linux. To reproduce the [462 registered audits](Verification/active-audits.txt), run

```sh
Verification/check
```

This command verifies the [GraphIso](External/graph-iso-lean/README.md) and [Tau Ceti](External/tau-ceti/README.md) sources, builds the registered targets with warnings treated as errors and runs the Lean audits. It records the input hashes and individual reports under `.lake/verification/`, checks the input hashes again and regenerates the dependency graph and its summary. The [inventory audit](Verification/Inventory.lean) checks the exact type of the main theorem and the scope of the classification hypothesis. The tests for [the algorithm](Verification/FPTAudit.lean) and [CFSG](Verification/CFSGAudit.lean) each expand the public specification independently. The [axiom audit](Verification/AxiomAudit.lean) examines the logical dependencies of the project’s theorems.

The section identifiers in the [declaration register](Verification/pp.tsv) and [FPT map](Verification/explorer/fpt.tsv) refer to the M1 argument. They are independent of the paper’s section numbering. The audit suite runs entirely within this directory.

To refresh the graph from the last local build record, run `python3 -B Verification/status`. Gray entries indicate missing or stale evidence in that record. A fresh checkout has no local build record until `Verification/check` creates one.
