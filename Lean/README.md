# Graph isomorphism at bounded maximum degree in Lean 4

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Computation model and interfaces](https://xuda-ye-math.github.io/Graph-Isomorphism/verification.html) · [Joint theorem](Integration/LogSquared/Main.lean#L30) · [Global audit](Verification/GlobalAudit.lean) · [Build log](Build.log)

The Lean formalization of [Theorem 1](../Paper/main.pdf#page=13) is complete under one explicit mathematical hypothesis, the [covering direction of the classification of finite simple groups](GITheory/FPT/Classification.lean#L24). For two simple undirected graphs on the same number of vertices, one deterministic program decides isomorphism, returns an isomorphism if one exists, and returns a generating set for each full automorphism group on **both** branches.

## The theorem

[GI.log_squared_full_joint_of_cfsg](Integration/LogSquared/Main.lean#L30) chooses a finite bit RAM program $p$ and two natural numbers $a,b$ before the order $n$, the degree bound $d$, the two graphs or their adjacency lists are chosen. For every legal input it proves

$$
T(n,d) \le 2^{a\lceil\log_2(d+2)\rceil^2}(n+2)^b.
$$

For $n\ge 2$ and $d\ge 1$ this gives $d^{O(\log d)}n^{O(1)}$. The exact bound also covers $n=0$ and $d=0$. The [degree parameter](GIModel/Encoding.lean#L53) is absent from the input. The theorem gives a bound for every admissible $d$ and for the actual maximum of all row lengths in the two adjacency tables. Both clauses concern the same program and the same two exponents.

The shortest route through the proof statement starts at [GlobalAudit.Literal](Verification/GlobalAudit.lean#L33). It spells out the quantifiers, adjacency tests, initial memory, final register, generated subgroups and bit budget. [GlobalAudit.checked](Verification/GlobalAudit.lean#L92) proves this statement together with a second cost calculation and an explicit description of the output bits.

## The classification hypothesis

[GI.CFSG](GITheory/FPT/Classification.lean#L24) quantifies over every finite simple group. It asks for an isomorphism to a cyclic group of prime order, an alternating group of degree at least five, a listed classical or exceptional group of Lie type, or one of the 26 sporadic presentations. The alternatives can overlap. The statement only requires coverage of finite simple groups. The [independent expansion](Verification/GlobalAudit.lean#L23) agrees with this proposition by definitional equality.

[Tau Ceti](External/tau-ceti/) supplies the sporadic presentations. The [external string solver](External/GraphIsomorphismLog2/Workspace/Cited/Facts.lean) uses results supplied by [AxiomMath](https://github.com/AxiomMath/CFSG). The [external library guide](External/README.md) credits the authors and links to the original repositories, licenses and pinned revisions. This build leaves the classification premise explicit.

## Input and output

Vertices have labels $0,\ldots,n-1$. A [legal presentation](GIModel/Encoding.lean#L21) lists every neighbor of each vertex exactly once, in any order. The graphs may be disconnected. The guarantee covers all such encodings.

The [bit encoding](Isomorphism/Enumeration/Evaluator.lean#L23) writes a natural number $k$ as $k$ one bits followed by a zero. Each list begins with its length. A vertex $i$ is encoded as the natural number $i+1$. The input is the order followed by two lists of $n$ rows. Each row is itself a list of vertex labels.

The [output](Isomorphism/LogSquared/Words.lean#L27) starts with one bit. A one is followed by the images of the vertices under a permutation from the first graph to the second. A zero asserts that no such permutation preserves adjacency in both directions. The two length-prefixed lists of permutations follow in either case. Each permutation is a list of $n$ images with a length header.

[GeneratesAut](GIModel/FullReply.lean#L25) requires each list to have at most $(n+1)^2$ entries. A permutation lies in its generated subgroup **if and only if** it preserves adjacency. This checks both the correctness of every generator and the completeness of the group.

## Computation model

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

## Verification

The [build log](Build.log) records a successful Lean 4.36.0 build. Its last module is [Verification.GlobalAudit](Verification/GlobalAudit.lean). The eight audited theorems use only the standard axioms of propositional extensionality, classical choice and quotient soundness. The classification is a hypothesis of the theorem and remains visible in its type.

| Evidence | Coverage |
| --- | ---: |
| Project modules compiled from source, including the audit | 17,794 |
| Third-party modules compiled from source | 5,121 |
| Total compiled modules | **22,915** |
| Cached Mathlib modules, counted separately | 8,713 |
| Supplied CFSG modules | 48,958 |
| Supplied Certificates modules | 11,824 |

The [166 original interface sources](External/cfsg/Imports.md) correspond to the direct imports of 68 compiled modules. They are included for inspection. Their complete supplied input inventory is verified separately. Neither these inputs nor Mathlib contributes to the 22,915 source compilations.

The build ran for 8,071.3 seconds and exited with status 0. The log retains compiler warnings from two upstream libraries. Its final report reconciles the sources, products, input identities, theorem audit and ordered module records.

### What the audit covers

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

From the repository root, enter `Lean`. The following commands read the existing evidence without starting Lean. The checksum identifies this particular run. A fresh run has different timestamps and can finish independent modules in a different order.

```sh
cd Lean
printf '%s  %s\n' 6129ec184f5baa34719d818104fed5c6b7d0134b46caa570a3a04230fd0eaec4 Build.log | sha256sum -c -
grep -E 'depends on axioms|Global axiom audit passed|22915/22915|All source modules|Exit code:' Build.log
```

Look for eight axiom reports, the final record for `Verification.GlobalAudit`, the coverage check and exit code zero. The axiom reports describe the logical dependencies of proofs of implications. They do not discharge the hypothesis `GI.CFSG`.

### Reproduce the build

Use a fresh Git checkout on x86-64 Linux. The [driver](Verification/guard) expects Python 3.11 or newer, Git, the [pinned Lean 4.36.0 toolchain](lean-toolchain), cgroup v2 and a user systemd manager with delegated memory control. It checks the compiler commit, the source tree, the cache and the supplied inputs. Work in `Lean/` for every step below. The repository contains source files and a recorded log. The following two sets of binary inputs must be provisioned separately.

1. **Mathlib.** Put a clean Git checkout of [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) in `.lake/packages/mathlib`. Obtain its matching cache in a separate scratch checkout. Copy the `Mathlib/` directory and `Mathlib.*` files from the scratch checkout’s `.lake/build/lib/lean/` into the corresponding directory in the clean Mathlib checkout. This includes the import metadata in the `.ilean` files. Keep all other packages out of `.lake/packages/`. The eight Mathlib prerequisites are already present as sources under [External](External/).
2. **AxiomMath.** Follow the [input inventory and preparation instructions](External/cfsg/Inputs.md). Supply the two directories `CFSG/` and `Certificates/` under `External/cfsg/.lake/build/lib/lean/`. They contain the exact 60,782 input modules for the recorded build. The 166 source files in the [import map](External/cfsg/Imports.md) make the interfaces available to read. Those files alone cannot replace the supplied artifacts.

The following checks read both inventories without compiling any modules or writing a log. Compare the two fingerprints printed by the source audit with the opening lines of [Build.log](Build.log). The separate input check reads all five files for each supplied module and checks their joint digest.

```sh
Verification/guard --audit
python3 -B - <<'PY'
import runpy
runpy.run_path("Verification/guard")["check_inputs"]()
PY
```

To run a fresh verification, keep the recorded log outside the new build directory. Start with no project output directory and no other compiled dependencies. The driver creates `Build.log` exclusively and compiles each module once its imports are ready.

```sh
saved=$(mktemp -d)
mv Build.log "$saved/Build.log"
printf 'Original log saved in %s\n' "$saved"
GI_JOBS=12 Verification/guard
```

Follow the run from another terminal in the same `Lean/` directory.

```sh
tail -n 12 -F Build.log
```

Every completion line names one module. The denominator stays at 22,915 from the first line onward. The recorded run used twelve workers, a 12 GiB limit per worker, a 30 GiB aggregate limit and a 12 GiB host reserve. Set `GI_JOBS` to a smaller positive integer for fewer workers. The driver also enforces a host reserve and requires at least 25 GiB available at launch.

The final check compares the sets of declared sources, successfully compiled modules, generated `.olean` and `.ilean` files and logged module names. It repeats the source and Mathlib checks and requires a successful global theorem audit. Only a completed run with exit code zero verifies the build.

## Comparison with the paper

The [verification note on p. 291](../Paper/main.pdf#page=302) describes two places where the constructions differ. Chapter 12 and the [formal reduction](GITheory/Bound/LogSquared/TwoPass.lean#L45-L64) use the same square-root cutoff. In Lean, a [second pass](GIReduce/Bound/LogSquared/Wide/Passes.lean#L56) on one coordinate gives the [linear degree estimate](GIReduce/Bound/LogSquared/Wide/Domains.lean#L46) directly.

For automorphism groups, the paper compares connected components and exchanges isomorphic copies. Lean uses a [stabilizer chain](GITheory/Graph/Recovery/Chain.lean) on the entire vertex set. At each vertex it keeps a representative for every attainable image under the stabilizer of earlier vertices. Successively removing these representatives from an arbitrary automorphism leaves the identity, so the representatives generate the whole group.
