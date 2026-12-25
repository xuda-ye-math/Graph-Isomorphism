# Graph isomorphism at bounded maximum degree in Lean 4

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Computation model and interfaces](https://xuda-ye-math.github.io/Graph-Isomorphism/verification.html) · [Verification](#verification) · [GI.log](GI.log) · [CFSG.log](CFSG.log)

The Lean verification of [Theorem 1](../Paper/main.pdf#page=13) has two parts. Each has its own statement, audit and record.

1. **Graph isomorphism using `GI.CFSG`.** The [graph theorem](Integration/LogSquared/Main.lean#L30-L43) takes the classification of finite simple groups as an explicit hypothesis. For two simple undirected graphs of the same order, one deterministic program decides isomorphism, returns an isomorphism if one exists and returns a generating set for each full automorphism group on **both** branches.
2. **Deriving `GI.CFSG` from AxiomMath.** The [Equivalence module](Equivalence/Classification.lean#L19-L24) proves the exact hypothesis required in part 1 using [AxiomMath’s classification theorem](https://github.com/AxiomMath/CFSG). The [resulting graph theorem](Equivalence/Main.lean#L25-L34) has no remaining classification parameter. Both parts use the precompiled inputs described under [Verification](#verification).

## 1. Graph isomorphism using GI.CFSG

[GI.log_squared_full_joint_of_cfsg](Integration/LogSquared/Main.lean#L30) chooses a finite bit RAM program $p$ and two natural numbers $a,b$ before the order $n$, the degree bound $d$, the two graphs or their adjacency lists are chosen. For every legal input it proves

$$
T(n,d) \le 2^{a\lceil\log_2(d+2)\rceil^2}(n+2)^b.
$$

For $n\ge 2$ and $d\ge 1$ this gives $d^{O(\log d)}n^{O(1)}$. The exact bound also covers $n=0$ and $d=0$. The [degree parameter](GIModel/Encoding.lean#L53) is absent from the input. The theorem gives a bound for every admissible $d$ and for the actual maximum of all row lengths in the two adjacency tables. Both clauses concern the same program and the same two exponents.

The shortest route through the proof statement starts at [GlobalAudit.Literal](Verification/GlobalAudit.lean#L33). It spells out the quantifiers, adjacency tests, initial memory, final register, generated subgroups and bit budget. [GlobalAudit.checked](Verification/GlobalAudit.lean#L92) proves this statement together with a second cost calculation and an explicit description of the output bits.

The theorem asserts the existence of a program with finite syntax in classical mathematics. The proof uses `Classical.choice`. It does not extract a standalone executable.

### The classification input

[GI.CFSG](GITheory/FPT/Classification.lean#L24) asks for an isomorphism from each finite simple group to a cyclic group of prime order, an alternating group of degree at least five, a listed classical or exceptional group of Lie type, or one of the 26 sporadic presentations. The alternatives may overlap. No order estimate or algorithm is assumed. The [independent expansion](Verification/GlobalAudit.lean#L23-L31) checks two ways of writing this same local proposition by definitional equality.

### Input and output

Vertices have labels $0,\ldots,n-1$. A [legal presentation](GIModel/Encoding.lean#L21) lists every neighbor of each vertex exactly once, in any order. The graphs may be disconnected. The guarantee covers all such encodings. No behavior is specified for malformed words or pairs of unequal order.

The [bit encoding](Isomorphism/Enumeration/Evaluator.lean#L23) writes a natural number $k$ as $k$ one bits followed by a zero. Each list begins with its length. A vertex $i$ is encoded as the natural number $i+1$. The input is the order followed by two lists of $n$ rows. Each row is itself a list of vertex labels.

The [output](Isomorphism/LogSquared/Words.lean#L27) starts with one bit. A one is followed by the images of the vertices under a permutation from the first graph to the second. A zero asserts that no such permutation preserves adjacency in both directions. The two length-prefixed lists of permutations follow in either case. Each permutation is a list of $n$ images with a length header.

[GeneratesAut](GIModel/FullReply.lean#L25) requires each list to have at most $(n+1)^2$ entries. A permutation lies in its generated subgroup **if and only if** it preserves adjacency. This checks both the correctness of every generator and the completeness of the group.

### Computation model

The [machine](GIModel/Program.lean) starts with the input in register 0, every other register empty and all memory bits zero. Register 1 holds the final output. Registers contain stacks of bits. An address is a whole finite bit string. A program is a finite syntax tree with fixed register indices.

| Instruction | Effect | Bit cost |
| --- | --- | ---: |
| Skip, sequence, branch, loop | Advance control, optionally testing whether a stack is empty or reading its top bit | $1$ |
| Push or pop | Add or remove one bit at a stack head | $1$ |
| Load | Read one bit from an address of length $k$ and push it | $k+2$ |
| Store | Write the top bit of the source stack at an address of length $k$ | $k+2$ |

The [evaluator](GIModel/Program.lean#L101) receives fuel to bound the number of transitions it simulates. The program cannot inspect this fuel. Exhaustion with instructions remaining gives no result. A successful computation has to halt and satisfy the full inequality

$$
|w| + N_{\mathrm{steps}} + N_{\mathrm{reads}} + N_{\mathrm{writes}} + B_{\mathrm{addresses}} + |y| \le T_{\mathrm{budget}}(n,d).
$$

Here $w$ and $y$ are the complete input and output words. The address term sums the lengths of the addresses immediately before each load or store. The [second interpreter](Isomorphism/LogSquared/Recount.lean) keeps the four execution counters separately. Its equivalence proof identifies the final state and the total of these counters with those of the original evaluator. The [receipt](Isomorphism/LogSquared/Receipt.lean#L15) adds both word lengths and checks the answer as bits.

## 2. Deriving GI.CFSG from AxiomMath

[AxiomMath’s certified theorem](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/Certified/Classification.lean#L4615-L4617) uses [Tau Ceti’s classification statement](External/tau-ceti/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean#L54-L64). It provides an index and an isomorphism to the corresponding group. The graph proof uses different concrete models for several families. It needs the implication from the upstream statement to the local one. The proof constructs the required witnesses without requiring a bijection between the two lists.

| Declaration in `GI.Equivalence` | What Lean checks |
| --- | --- |
| [axiomMath](Equivalence/Classification.lean#L19-L21) | Apply `CFSG.Certified.classification_finite_simple_groups` to obtain `TauCeti.ClassificationStatement.{0}`. |
| [of_classification](Equivalence/Families.lean#L67-L68) | Given that statement as a variable, convert each index to a catalogue entry and construct a local witness. |
| [classification](Equivalence/Classification.lean#L24) | Apply this implication to `axiomMath` to prove `GI.CFSG`. |
| [graph_isomorphism](Equivalence/Main.lean#L25-L34) | Supply `classification` to `GI.log_squared_full_joint_of_cfsg` and derive both degree bounds, the expanded statement and the independent count for the same program. |

The [catalogue conversion](Equivalence/Coverage.lean) applies AxiomMath’s `catalogBridgeFor_all`. The [case split](Equivalence/Families.lean) then constructs the witnesses below.

| Family | Mathematical step |
| --- | --- |
| [Prime cyclic, alternating and sporadic](Equivalence/Coverage.lean) | Use the first two witnesses directly. For each sporadic index, compose the isomorphism with one to its Tau Ceti presentation, including the Monster case. |
| [Classical](Equivalence/Classical.lean) | Compare linear, symplectic, unitary and three orthogonal cases with the projective models used by the graph proof. |
| [Split exceptional](Equivalence/Split.lean) | Match the root data and adjoint operators for $G_2,F_4,E_6,E_7,E_8$. |
| [Diagram twists](Equivalence/Twist.lean) | Intertwine the diagram and Frobenius actions for ³D₄ and ²E₆ and pass to the fixed groups. |
| [Suzuki](Equivalence/Suzuki.lean) | Reparametrize the torus to identify the matrix generators. |
| [Small Ree](Equivalence/Ree/Small.lean) | Match generators [in both directions](Equivalence/Ree/SmallGeneration.lean) in dimension seven and transport the derived central quotient for the admissible field sizes. |
| [Large Ree and Tits](Equivalence/Ree/Large.lean) | Identify the [fixed group](Equivalence/Ree/LargeGeneration.lean#L109) with Wilson’s 26-dimensional model and take the derived central quotient, including the field of order two. |

The [external string solver](External/GraphIsomorphismLog2/Workspace/Cited/Facts.lean#L37-L39) uses the AxiomMath theorem independently. The [external library guide](External/README.md) gives the original repositories, contributors, licenses and pinned revisions.

## Verification

[GI.log](GI.log) ends with [Verification.GlobalAudit](Verification/GlobalAudit.lean). [CFSG.log](CFSG.log) checks that run’s log and compiler products, then builds the [Equivalence](Equivalence/) source tree in an empty temporary directory. It ends with [Equivalence.Audit](Equivalence/Audit.lean). Both runs use Lean 4.36.0. The second run uses the existing graph build and counts only the additional sources.

| Run | Sources compiled | Audited theorems | Elapsed | Exit code |
| --- | ---: | ---: | ---: | ---: |
| [GI.log](GI.log) | 17,794 project + 5,121 third-party = **22,915** | 8 | 8,071.3 s | 0 |
| [CFSG.log](CFSG.log) | **37** additional modules | 7 | 281.8 s | 0 |

### Trust in external inputs

| Precompiled input | Inventory | What the driver checks |
| --- | ---: | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | 8,713 modules | Pinned revision, named `.olean` digests and import metadata. All eight prerequisite packages build from source. |
| [AxiomMath/CFSG and Certificates](External/cfsg/Inputs.md) | 48,958 + 11,824 modules | A joint SHA-256 inventory over five files per module, checked against the pinned input. |

SHA-256 identifies the recorded bytes. It cannot establish how an upstream binary was produced. The two runs rely on the Lean toolchain and the integrity of the supplied inputs. Lean’s `collectAxioms` uses the imported declarations and their metadata. It does not replay the entire upstream classification proof from source. The inventories include all provisioned modules, whether or not a particular theorem depends on them.

The [166 retained upstream interfaces](External/cfsg/Imports.md) are the direct imports of 68 files in the graph build. Two files in the supplemental build import interfaces already in that set. The retained sources are available for inspection and excluded from both source counts.

### What the audit covers

The [supplemental audit](Equivalence/Audit.lean#L20-L69) checks seven theorems and 19 required direct references in their proof terms, including the call to AxiomMath and the application of the graph theorem. Across both audits the reported transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [eight declarations](Verification/GlobalAudit.lean#L112-L130) below are the entry points for checking the result. Each takes the classification hypothesis explicitly. The last four describe services used by the [paper on excluded topological minors](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/). The audit here covers those services, leaving their downstream application to that paper.

| Declaration in namespace `GI` | What to check |
| --- | --- |
| [log_squared_full_joint_of_cfsg](Integration/LogSquared/Main.lean#L30-L43) | One graph program meets both the promised and the actual degree bounds. |
| [log_squared_recount_of_cfsg](Integration/LogSquared/Main.lean#L47-L54) | The same program meets the bound when every cost is counted separately. |
| [log_squared_ranges_of_cfsg](Integration/LogSquared/Main.lean#L59-L66) | The advertised bound gives polynomial time throughout $d \le 2^{O(\sqrt{\log n})}$. |
| [Verification.GlobalAudit.checked](Verification/GlobalAudit.lean#L92-L98) | The expanded graph theorem, the second count and the output bits hold together. |
| [log_squared_explicit_of_cfsg](Integration/LogSquared/Main.lean#L70-L72) | One program handles coset intersection, compatible tables and string transport. The composition-factor bound applies to the quotient. |
| [log_squared_services_of_cfsg](Integration/LogSquared/Exports.lean#L57-L59) | The explicit-action interface comes with the leaf algorithms for each fixed slot exponent. |
| [log_squared_vectors_of_cfsg](Integration/LogSquared/Exports.lean#L74-L76) | Vector transport satisfies the composition and slot conditions specified in its input type. |
| [log_squared_all_vectors_of_cfsg](Integration/LogSquared/Exports.lean#L80-L82) | The answer describes the entire transporter for a pair of vectors, including zero vectors and empty transporters. |

The [string interface](Integration/LogSquared/StringInterface.lean) connects the proof to the [formalized string algorithm](Integration/LogSquared/StringProvider.lean). Its execution and the conversion of the arguments and answer are part of the running time. No string solver is supplied as an extra theorem hypothesis.

### Inspect the recorded result

From the repository root, run these commands to check both recorded runs without starting Lean. A fresh verification will have different timestamps.

```sh
cd Lean
printf '%s  %s\n' 6129ec184f5baa34719d818104fed5c6b7d0134b46caa570a3a04230fd0eaec4 GI.log | sha256sum -c -
printf '%s  %s\n' 827852858b54ad99d61eae567e167d54cee753652a5ab5afb2c2a2e72e4714d2 CFSG.log | sha256sum -c -
grep -E 'depends on axioms|Global axiom audit passed|22915/22915|All source modules|Exit code:' GI.log
grep -E 'Proof dependency|depends on axioms|Classification and graph audit passed|37/37|All supplemental sources|Exit code:' CFSG.log
```

Look for the final coverage check and exit code zero in each file. The first log records the theorem with the explicit classification hypothesis. In the second log, follow `GI.Equivalence.axiomMath` to `classification` and then `graph_isomorphism`.

`GI.log` is the [original graph build record](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/b7b6d028fd6b50a319d4e50da288f98df69c6cb3/Lean/Build.log) under a new filename, byte for byte. Adding the optional Lake target changed the overall source fingerprint. The current driver checks the core inventory both with the current Lake configuration and with the digest of the [original configuration](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/b7b6d028fd6b50a319d4e50da288f98df69c6cb3/Lean/lakefile.toml). The latter reproduces the source fingerprint in `GI.log`. Each log identifies the driver used for that run.

### Reproduce the build

Use a fresh Git checkout on x86-64 Linux. The [driver](Verification/guard) expects Python 3.11 or newer, Git, the [pinned Lean 4.36.0 toolchain](lean-toolchain), cgroup v2 and a user systemd manager with delegated memory control. It checks the compiler commit, the source tree, the cache and the supplied inputs. Work in `Lean/` for every step below. The repository contains source files and the two recorded logs. The following two sets of binary inputs must be provisioned separately.

1. **Mathlib.** Put a clean Git checkout of [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) in `.lake/packages/mathlib`. Obtain its matching cache in a separate scratch checkout. Copy the `Mathlib/` directory and `Mathlib.*` files from the scratch checkout’s `.lake/build/lib/lean/` into the corresponding directory in the clean Mathlib checkout. This includes the import metadata in the `.ilean` files. Keep all other packages out of `.lake/packages/`. The eight Mathlib prerequisites are already present as sources under [External](External/).
2. **AxiomMath.** Follow the [input inventory and preparation instructions](External/cfsg/Inputs.md). Supply the two directories `CFSG/` and `Certificates/` under `External/cfsg/.lake/build/lib/lean/`. They contain the exact 60,782 input modules for the recorded build. The 166 source files in the [import map](External/cfsg/Imports.md) make the interfaces available to read. Those files alone cannot replace the supplied artifacts.

The following checks read both inventories without compiling any modules or writing a log. Compare the fingerprints with the opening lines of [CFSG.log](CFSG.log) and the original core fingerprint in [GI.log](GI.log). The separate input check reads all five files for each supplied module and checks their joint digest.

```sh
Verification/guard --audit
python3 -B - <<'PY'
import runpy
runpy.run_path("Verification/guard")["check_inputs"]()
PY
```

To run both stages in a clean checkout, move the recorded logs out of the build tree first. Each stage creates its log exclusively. Leave the new `GI.log` and the graph compiler products in place for the second command.

```sh
saved=$(mktemp -d)
mv GI.log CFSG.log "$saved/"
printf 'Original logs saved in %s\n' "$saved"
GI_JOBS=12 Verification/guard && Verification/guard --cfsg
```

From another terminal in `Lean/`, follow the log for the active stage.

```sh
tail -n 12 -F GI.log
# Once the graph build finishes, switch to the supplemental run.
tail -n 12 -F CFSG.log
```

Every completion line names one module. The denominators are fixed at 22,915 and 37 respectively. The graph run used twelve workers with a 30 GiB aggregate cap. Set `GI_JOBS` lower to use fewer workers. The classification check uses one worker and a 16 GiB aggregate cap. Both runs limit each Lean worker to 12 GiB, reserve 12 GiB for the host and require at least 25 GiB available at launch.

The graph build reconciles declared sources, successfully compiled modules, generated `.olean` and `.ilean` files and the log. The supplemental build checks the graph record and all six compiler products per graph module before compiling. It compares module names and imports, hashes the products again at the end and checks that the graph build has not changed. The supplemental products are temporary. If the graph build and its log are already present, move only the existing `CFSG.log` aside and run `Verification/guard --cfsg`.

## Comparison with the paper

The [verification note on p. 291](../Paper/main.pdf#page=302) describes two places where the constructions differ. Chapter 12 and the [formal reduction](GITheory/Bound/LogSquared/TwoPass.lean#L45-L64) use the same square-root cutoff. In Lean, a [second pass](GIReduce/Bound/LogSquared/Wide/Passes.lean#L56) on one coordinate gives the [linear degree estimate](GIReduce/Bound/LogSquared/Wide/Domains.lean#L46) directly.

For automorphism groups, the paper compares connected components and exchanges isomorphic copies. Lean uses a [stabilizer chain](GITheory/Graph/Recovery/Chain.lean) on the entire vertex set. At each vertex it keeps a representative for every attainable image under the stabilizer of earlier vertices. Successively removing these representatives from an arbitrary automorphism leaves the identity, so the representatives generate the whole group.
