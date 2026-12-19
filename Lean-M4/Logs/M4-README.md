# M4 verification record

**19 December 2026 UTC.** Lean 4.36.0 checked [the joint theorem](../Isomorphism/SingleExponential/OfCFSG.lean#L61) against [the planned statement](../PLAN-M4.md#1-acceptance-criterion). Its sole mathematical hypothesis is [`GI.CFSG`](../GITheory/FPT/Classification.lean#L20), the covering direction of the classification of finite simple groups in the specified models.

One deterministic bit RAM program decides isomorphism of simple undirected graphs and, on success, outputs a permutation preserving adjacency in both directions. The program and the constants $a,b\in\mathbb{N}$ are fixed before the order $n$, the promised maximum degree $d$ and the two input graphs. The same bound holds with $d$ measured directly from their adjacency lists. The program receives only the graph pair. The bound

$$
|\mathrm{input}|+\mathrm{cost}+|\mathrm{output}|\le 2^{ad}(n+2)^b
$$

includes every bit of the answer. The [interpreter](../GIModel/Program.lean#L97) uses fuel to limit the number of simulated transitions. The charged cost sums their individual prices, including address lengths for memory accesses.

## Acceptance results

| Check | Result |
| --- | --- |
| [Independent statement](M4-Signature.lean) and [Lean output](M4-Signature.log) | The manually restated type and universe parameters agree exactly. The independent proof also assembles the program from the two component procedures. |
| [Valid inputs and both answers](../Verification/SingleExponentialInstancesAudit.lean) | Every graph pair admits an input presentation. One common program must give the empty permutation at order zero and a negative answer on the complete and empty graphs of order two. These checks are proofs about executions. |
| [Specification controls](M4-Controls.log) | The literal specification passed. Lean rejected all 34 [mutated types](M4Controls.py) at the application with a type mismatch. These tests check the exported type. They make no claim about the truth of the variations. |
| [Clean build](M4-Build.log) and [per-module index](M4-Compilation.tsv) | 11,021 local modules and 349 bundled modules. Each of the 11,370 has exactly one fresh Lake `Built` record. All 37 [batches](M4-Batches.log) passed. Lake then reported all targets up to date with `--no-build`. |
| [Object comparison](M4-Comparison.log) | All 12,068 SHA-256 values agree with the earlier build, including the private and server parts of the 349 split modules. Nine previous objects with no current source were absent from the fresh build. |
| [Full checks](M4-Check.log) and [audit index](M4-Audits.tsv) | 495 of 495 passed. The earlier [incremental run](M4-Incremental.log) covered exactly the [same audit sources](M4-Incremental-Audits.tsv). [All individual reports](M4-Reports.log) are included in audit order. |
| [Classification expansion](M4-CFSG.log) and [catalogue check](M4-Catalogue.log) | The expansion of `GI.CFSG` agrees by definitional equality. The separate catalogue interface compiles with its declared inputs. These inputs do not occur in the joint theorem. |
| [Proof dependencies](M4-Dependencies.log) | The joint theorem reaches 180,822 declarations, including 130,904 theorems, across 11,188 modules. The only logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The traversal rejects unsafe or partial dependencies. |
| [Proof graph](../dependencies.html#proof/Main) and [layout check](M4-Graph.log) | All 42 displayed declarations are reachable from the joint theorem. Of the 58 arrows, 54 trace dependency paths and four identify consumers with an explicit `GI.CFSG.Factors` premise supplied at assembly. |
| [Kernel replay](M4-Replay.log) | Lean rechecked 200,919 declarations, including every one of the 132,413 theorem bodies. Standard replay omitted 701 unsafe or partial non-theorems. The four single-exponential entry points passed the premise and conclusion checks. |
| [Outline validation](M4-PP.log) and [inventory](M4-Inventory.log) | The validator checked 77 Markdown files and 14,739 KaTeX expressions. Lean checked 147 selected declaration links. The index is a guide to the implementation, with separate entries for partially matched or additional results in the outline. |

### What the counts measure

The axiom audit covers 111,084 theorem declarations in the five project libraries. The [replay](M4Replay.lean) reads 201,620 declarations from those libraries and the bundled GraphIso, Tau Ceti and CFSG libraries. It reads private proof bodies and checks 899 repeated theorem bodies under fresh names. Its initial environment has 5,413 supporting modules and excludes all eight libraries under test. Replay uses the same Lean kernel as the original build. The proof dependency traversal starts from one theorem and follows its dependencies into Lean and Mathlib.

The [installed solver](../Isomorphism/SingleExponential/Projection/Installed.lean) proves correctness and cost for the prime-field single-subspace [interface](../GIReduce/Auxiliary/Input.lean) used by the graph algorithm. The [synchronization audit](../Verification/SingleExponentialSynchronizationAudit.lean) checks the sixteenth-power estimate required by the recursion. The ordered-list extension in [6·18](../../Pseudo-Proofs/6_auxiliary/18_algorithm.md), full automorphism-group output and the smaller bound in the public paper are outside this verification. The theorem gives existence of the program and constants. Numerical exponents, executable extraction and a proof of classification itself are separate goals.

## Reproduction

The [backup readback](M4-Backup.log) verified all 106,907 archive members before [cache isolation](M4-Cache.log). The [build](M4-Build.log) ran from 05:45:13 to 08:17:48 UTC, with the project build directory, configuration artifacts and generated proof records absent at the start. The installed toolchain and package dependencies, including Mathlib, were retained. All 49 processes in the [guard log](M4-Guards.tsv) exited successfully. The largest observed peak per job was 5.75 GiB. The kernel replay took 28 minutes and 53 seconds.

Start with the [pinned toolchain and build instructions](../README.md#verification). To reproduce a clean build use a fresh project checkout. In an existing tree the build reuses its current objects. After the library build and active checks, run the following from `Lean/`.

```sh
GI_GIB=8 Verification/guard lake env lean -j2 -DwarningAsError=true Logs/M4-Signature.lean
GI_GIB=8 Verification/guard lake env python3 -B Logs/M4Controls.py
GI_GIB=12 Verification/guard lake env lean -j2 --run Logs/M4Replay.lean
```

For the optional [offline graph test](M4Graph.cjs), run `node Logs/M4Graph.cjs` from the same directory. This checks 170 layouts, validates arrow directions and checks reachability in both views.

The exact replay command has a 45-minute limit. Ordinary guarded jobs have a 20-minute limit. Each job stays within its memory cap. The queue reserves 12 GiB for the host.

To compare the [archived records](M4-SHA256SUMS) and [12,028 frozen inputs](M4-Inputs.sha256) with this copy, run the following from `Lean/`.

```sh
(cd Logs && sha256sum --quiet -c M4-SHA256SUMS)
(cd .. && sha256sum --quiet -c Lean/Logs/M4-Inputs.sha256)
```

On the original installation, `sha256sum --quiet -c Logs/M4-Objects.sha256` checks the [compiled objects](M4-Objects.sha256). Different installations may produce different bytes. The [M3 record](README.md) has a separate checksum list.
