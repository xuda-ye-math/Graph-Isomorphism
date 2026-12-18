# Graph isomorphism at bounded maximum degree · Lean M4

[Checked handoff](Checkpoint.lean) · [Resume work](RESUME-M4.md) · [Mathematical plan](PLAN-M4.md) · [M4 proof outline](Pseudo-Proofs/README.md) · [Lean skill](Skills/lean/SKILL.md) · [Check results](Handoff/README.md)

**Work in progress, frozen on 18 December 2026 at 18:51:16 UTC.** The last completed result in this tree is [M3](Isomorphism/Enumeration/OfCFSG.lean). M4 asks for a deterministic decision and witness algorithm with a single-exponential dependence on maximum degree, assuming only the [classification statement](GITheory/FPT/Classification.lean).

$$
T(n,d) \le 2^{a d}(n+2)^b.
$$

One program and fixed natural numbers $a,b$ must work for every graph size, degree and valid ordering of the adjacency lists. A positive result must include an actual isomorphism. The cost includes the input, all charged transitions and the output.

## Start here

1. Read [Checkpoint.lean](Checkpoint.lean). `Target` is a proposition. `target_iff` connects it to the library interface. The proof of `frontier` displays the remaining inputs. There is no theorem that supplies all of them yet.
2. Read [RESUME-M4.md](RESUME-M4.md). It identifies a self-contained next task and the boundary between the two outstanding branches. The [small-table task](Handoff/SmallTable.md) can be developed without the experimental changes.
3. Use this directory as the Lake root. The [bundled outline](Pseudo-Proofs/README.md) is pinned to the M4 proof route. It is independent of revisions to the paper and to the stronger outline in the parent repository.

The base tree passed a cache-assisted build of all five libraries, the checkpoint, twelve M4 audits, the inventory and the earlier joint catalogue audit. The [ordinary traversal patch](Handoff/ordinary.patch) is separate. It contains unfinished changes and has no whole-tree build claim.

## Reproduce the checks

The package pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the supplied manifest. The following commands start in this directory on Linux with Elan, Python 3.11+, a user systemd session and cgroup v2.

```bash
sha256sum -c --quiet Handoff/SHA256SUMS
GI_GIB=8 Verification/guard lake exe cache get
GI_GIB=8 Verification/build --threads 2
GI_GIB=8 Handoff/check
```

The first command verifies the untouched source snapshot. Skip the cache download if the dependencies are already installed. The batched build can be resumed with the same command. After a change, check an individual module first, then rebuild its importers.

```bash
GI_GIB=8 Verification/guard lake --wfail build +Isomorphism.SingleExponential.Auxiliary.Double.Pending:olean
GI_GIB=8 Verification/guard lake env lean -j2 -DwarningAsError=true Checkpoint.lean
```

On systems without the Linux guard, use a suitable local memory limit and run the Lake commands directly. The underlying root targets are `+GIModel:olean +GITheory:olean +GIReduce:olean +GIMachine:olean +Isomorphism:olean`. The [replay script](Handoff/check) lists all selected checks. No AI service is required to build or verify Lean.

## Files for a collaborator

| Path | Role |
| --- | --- |
| [GIModel](GIModel/SingleExponential.lean) | Encoding, RAM execution, correctness and the uniform budget |
| [GITheory](GITheory/Auxiliary/SingleExponential) | Structural lemmas and quantitative bounds |
| [GIReduce](GIReduce/Auxiliary/SingleExponential) | Algorithms, exact answers and recursion |
| [GIMachine](GIMachine/Auxiliary/SingleExponential) | Machine-visible representations, formula inputs and packets |
| [Isomorphism](Isomorphism/SingleExponential) | Implementations, physical replay and graph-level assembly |
| [Verification](Verification) | Audit sources, premise registry and guarded build tools |
| [External](External) and [Integration](Integration/CFSG/README.md) | Pinned definitions and optional classification integration |
| [Skills/lean](Skills/lean/SKILL.md) | Optional Lean workflow, offline checks and bounded delegation |

The older proof graph below concerns the completed enumeration route. It does not track closure of the M4 hypotheses. Use the handoff above for M4.

<!-- progress:fpt -->
The baseline graph can be regenerated with `Verification/status` after recording a build.
<!-- /progress:fpt -->
