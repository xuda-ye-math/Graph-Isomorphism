# Verifying Milestone 2

[Statement](../../Isomorphism/Quartic/OfCFSG.lean#L109) · [Classification](../../GITheory/FPT/Classification.lean) · [Machine](../../GIModel/Program.lean) · [Dependency graph](../../dependencies.html#quartic/QuarticMain) · [Source inventory](Evidence/Inputs.sha256) · [Results](Evidence/Results.log)

The target is the **implication** `GI.quartic_joint_of_cfsg` on Lean 4.36.0. The classification hypothesis is a term in the theorem type. It remains present after kernel replay. The second route is a separate check on the interface to AxiomMath.

| Route | Mathematical inputs | Conclusions checked |
| --- | --- | --- |
| [Local models](../../Isomorphism/Quartic/OfCFSG.lean) | One argument of type `GI.CFSG` | `quartic_of_cfsg`, `quartic_explicit_of_cfsg`, `quartic_run_of_cfsg` and `quartic_joint_of_cfsg` |
| [Native catalogue](../../Isomorphism/Quartic/Catalogue.lean) | Coverage, sporadic identification and solvability of the indicated outer quotients | `quartic_of_catalogue`, `quartic_explicit_of_catalogue` and `quartic_run_of_catalogue`. The [joint audit](../JointCatalogueAudit.lean) also proves the conjunction with one triple of witnesses. |
| [Complete native application](../../Integration/CFSG/Main.lean) | Requires the three provider proofs from the pinned CFSG development | Outside the M2 build. No closed classification theorem is certified here. |

## Verification results

| Check | Result |
| --- | --- |
| [Build](Evidence/Build.log) | All 9,353 library modules have compilation records. Lake found all 26,123 jobs up to date with `--no-build`. This confirmation reused the existing compiled objects. |
| [Active suite](Evidence/Results.log) | All 470 audits passed with warnings treated as errors. Of these, 10 ran individually before the other 460 were distributed between two workers. |
| [Axiom audit](../AxiomAudit.lean) | Lean checked the axiom closure of 87,852 theorem entries in the five project libraries. The joint result uses only `propext`, `Classical.choice` and `Quot.sound` in addition to its explicit mathematical premise. |
| [Kernel replay](Evidence/Kernel.log) | Lean verified 165,326 declarations, including all 109,181 theorem bodies across the eight libraries. Its initial environment contained 5,411 supporting modules. It assigned fresh names to 733 repeated theorem entries and omitted 645 unsafe or partial non-theorems. |
| [Specification tests](Evidence/Controls.log) | The exact conjunction was accepted. All 14 deliberately incompatible types were rejected. |
| [Native project](Evidence/Integration.log) | The smoke application and native signature comparison passed with the pinned sources. The three classification theorems remain external inputs. |

## Reading the result

The program $p$ and the natural numbers $a,b$ come before the two universally quantified clauses. With $B(n,d)=2^{a d^4}(n+2)^b$, the first clause gives [`Answers`](../../GIModel/MainStatements.lean) for **every** common degree bound $d$ and **every** input word encoding the graphs. The second clause evaluates `RAM.run` on the word formed from the given rows, with $d$ the largest row length. The [equivalence proof](../../Isomorphism/Quartic/Evaluator.lean) fixes $p,a,b$ throughout.

| What to inspect | How to check it |
| --- | --- |
| Exact hypothesis | [`CFSGAudit`](../CFSGAudit.lean) expands all nine alternatives. [`QuarticOfCFSGAudit`](../QuarticOfCFSGAudit.lean) checks the implication on literal inputs and outputs. |
| Shared program and exponents | [`JointCatalogueAudit`](../JointCatalogueAudit.lean) compares the two conclusions under their common existential binders. [`Inventory`](../Inventory.lean) checks the declared scope and dependencies. |
| Execution | [`QuarticEvaluatorAudit`](../QuarticEvaluatorAudit.lean) checks the initial state, both degree maxima, successful termination and the answer in register one. The bound covers the input word, exact transition cost and output word. |
| Computation model | [`FiniteRAMAudit`](../FiniteRAMAudit.lean) and [`ControlRAMAudit`](../ControlRAMAudit.lean) check finite realizations. The model charges each addressed access for the address bits, one data bit and a control step. |
| Logical dependencies | [`AxiomAudit`](../AxiomAudit.lean) checks every project theorem. The permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. `#print axioms` omits ordinary theorem arguments, so the [printed statements](Evidence/Statements.log) are essential. |

## Reproducing the checks

Run the [compact build and active suite](../../README.md#verification) from `Lean-M2/` before running the three commands below. The installation uses a systemd user session. Each command runs separately with a memory cap and a host reserve.

```sh
GI_GIB=8 Verification/guard bash Verification/M2/Evidence/Inspect.sh
GI_GIB=8 Verification/guard lake env python3 -B Verification/M2/controls.py
GI_GIB=12 Verification/guard lake env lean -j1 -M 10700 -DwarningAsError=true --run Verification/M2/Replay.lean
```

The [inspection script](Evidence/Inspect.sh) prints the concrete group alternatives and the charged machine operations. It loads the single-premise proof on its own before opening a second Lean process for the three catalogue inputs.

The [specification test](controls.py) gives the production proof an independently written type. It then changes one requirement at a time. For example, one test omits the input cost and another computes $d$ from only the first graph. The expected type mismatches test the precision of the interface. They say nothing about the truth of a different complexity bound.

The [replay](Replay.lean) builds its foundation from Lean, Mathlib and their dependencies. It rejects a foundation containing any project or compact vendor module. It follows the compiled imports, checks them against the source inventory and reads the private declarations for split modules. Lean's kernel then checks the safe declarations again. Every theorem must occur with the original type and proof body. Where the same theorem name occurs more than once, the extra proof term is checked under a fresh name.

| Compact library | Modules, including entry files |
| --- | ---: |
| GIModel | 14 |
| GITheory | 1,998 |
| GIReduce | 2,995 |
| GIMachine | 1,425 |
| Isomorphism | 2,572 |
| GraphIso | 300 |
| TauCeti | 38 |
| CFSG catalogue | 11 |
| **Total** | **9,353** |

The [imports graph](../../dependencies.html#imports) omits five project entry files. GraphIso consists of 299 upstream modules plus a local import file. The 470 audit sources are executed separately. The source pins and [integration tests](../../Integration/CFSG/README.md) distinguish the compact catalogue from a checkout with the native definitions.

## Evidence

| Record | Scope |
| --- | --- |
| [Build](Evidence/Build.log) · [Compilation by module](Evidence/Compilation.tsv) | Incremental library build, compiler and package revisions, followed by a cache-only validation. |
| [Inputs](Evidence/Inputs.sha256) · [Object hashes](Evidence/Objects.sha256) | Frozen source digests and hashes of the 9,353 local `.olean` files and their 698 extra parts. |
| [Suite](Evidence/Audits.tsv) · [Full output](Evidence/Audits.log) · [Results](Evidence/Results.log) | Per-audit outcomes, inventory, library checks and scope. |
| [Timing and memory](Evidence/Memory.tsv) · [Replay record](Evidence/ProofRun.log) | Cgroup peaks and sampled private memory for the successful verification jobs, including the native interface tests. The memory figures include the worker processes within each job. |
| [Controls](Evidence/Controls.log) · [Kernel](Evidence/Kernel.log) | Literal-type test and rechecking of compiled declarations. |
| [Native signatures](Evidence/Integration.log) | Pinned source comparison and the native smoke and signature builds. No classification provider is an input to these checks. |
| [Interface review](Reviews/Interface.md) · [Machine and assumptions](Reviews/Machine.md) · [Port comparison](Reviews/Port.md) | Independent source reviews made during the migration. Each states its own scope. The build record above covers the final sources. |

### Checking the distribution

Run the following commands from `Lean-M2/`. The first comparison covers all Lean sources, pins, audit results and saved evidence. The second checks the evidence directory separately with GNU coreutils.

```sh
python3 -B Verification/check-release
(cd Verification/M2 && sha256sum --quiet --check SHA256SUMS)
```

[Inputs.sha256](Evidence/Inputs.sha256) is the unmodified manifest of the original run. The prefix `Lean/` denotes this directory. Its 55 entries under `Pseudo-Proofs/` describe the working quartic outline, which is separate from the stronger paper outline in this repository. The [release checker](../check-release) excludes those Markdown files and enumerates the few host or presentation scripts that changed. No Lean file, library pin or audit source is exempt. The saved logs, source digests and independent reviews are unchanged. The checksum for this README reflects the public paths and instructions.

[Objects.sha256](Evidence/Objects.sha256) records the original local cache. On that installation `sha256sum --quiet --check Verification/M2/Evidence/Objects.sha256` compares the compiled objects byte for byte. New builds can have different object hashes. Use the kernel replay above to check their declarations.
