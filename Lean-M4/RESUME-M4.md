# How to resume M4

**Source cut · 18 December 2026, 18:51:16 UTC.** Start in the directory containing this file. The five libraries compile together. The optional ordinary traversal experiment is a separate patch. Only the M3 endpoint in [Isomorphism/Enumeration/OfCFSG.lean](Isomorphism/Enumeration/OfCFSG.lean) currently derives a graph theorem at its advertised rate from classification alone.

## Open the right goal

Read [Checkpoint.lean](Checkpoint.lean) first. In Lean, `#check GI.M4Checkpoint.frontier` shows the remaining arguments. `GI.M4Checkpoint.target_iff` verifies that the complete statement reduces to

```lean
GI.CFSG → GI.UniformSingleExponentialGI
```

The eventual file is `Isomorphism/SingleExponential/OfCFSG.lean`. Once the services are constructed, use `GI.UniformSingleExponentialGI.joint` to state `GI.single_exponential_joint_of_cfsg (h : GI.CFSG)` with the expanded type in [the plan](PLAN-M4.md#1-acceptance-criterion). Derive `h.factors` internally. The [catalogue](GITheory/FPT/Classification.lean) specifies the classification premise. A table solver, a representation oracle, a runtime certificate and a bound on the order of an arbitrary auxiliary group would each be extra assumptions.

The [evaluator](Isomorphism/SingleExponential/Evaluator.lean) uses one program and one pair of exponents for the promised degree and the maximum row length. Preserve the actual permutation on acceptance, both negative and positive output encodings, arbitrary duplicate-free row order, and all charges including input and output. The program receives neither the degree nor a witness. Test $n=0$, $d=0$ and a supplied degree larger than the measured maximum.

## Two branches meet at graph assembly

| Branch | Already checked in the base | Work that remains |
| --- | --- | --- |
| Auxiliary | [Span reduction](Isomorphism/SingleExponential/Auxiliary/Double/Physical.lean), [tagged root](Isomorphism/SingleExponential/Auxiliary/Double/Root.lean), [forest inspection](Isomorphism/SingleExponential/Auxiliary/Forest/Inspect.lean), [delayed payload size](Isomorphism/SingleExponential/Auxiliary/Components/Size.lean) | Construct `Components.entries.Steps c`, its environment proof and the physical `Adaptive.Restrictor`. These give one solver together with `Physical`. |
| Ordinary | [Table prices](Isomorphism/SingleExponential/Tables/Prices.lean), [chief rendering](Isomorphism/SingleExponential/Chief/Install.lean), [ordinary checks](Verification/SingleExponentialOrdinaryAudit.lean) | Instantiate a single `Solvers rules`, `Entry.Replay k ordinary`, `42 ≤ k`, correctness and `Exact.Priced` for those same solvers. Part of this work is in the isolated experiment. |
| Graph | [Affine installation](Isomorphism/SingleExponential/Affine/Install.lean) and [joint evaluator](Isomorphism/SingleExponential/Evaluator.lean) | Supply both branches for the same auxiliary program, then expose only `GI.CFSG`. |

The [proof outline](Pseudo-Proofs/README.md) gives the mathematical order. The [cross-reference table](Verification/pp.tsv) is partial. An open row may already have intermediate Lean lemmas. A checked row certifies only its mapped statement. The inventory also covers older routes.

## Where to start in the auxiliary branch

For a separate, relatively independent assignment, implement the [small table service](Handoff/SmallTable.md) in outline 6·2. It has a fixed input and output type, and is needed by the orbit work. Confirm which branch another contributor is editing before integrating.

For the shortest step towards the graph interface, specialize the delayed branch of [Double/Pending.lean](Isomorphism/SingleExponential/Auxiliary/Double/Pending.lean). The steps below are a proposed implementation.

1. In a new module under `Isomorphism/SingleExponential/Auxiliary/Double`, restrict the unknown routine to ordinary `Double.Job` inputs. Use `Components.Pending.delegate` for a delayed node. The requests there consist of one smaller child. Prove preservation from `Pending.env_eq`.
2. Read the discriminator on the physical data. For the delayed case, remove the leading bit, run [Read.of_payload](Isomorphism/SingleExponential/Auxiliary/Components/Packet.lean), and apply [Read.next](Isomorphism/SingleExponential/Auxiliary/Components/Fresh.lean) to the displayed degree and coset. Apply [Read.job](Isomorphism/SingleExponential/Auxiliary/Rectangle/Job.lean) to the normalized series. This supplies the extra input of `Pending.handles`.
3. Combine both sides with a visible case split, retaining the order of the transcript. Apply `Components.entries.realizes` with `Components.entries_size`. The resulting theorem should ask only for the ordinary branch of this **two-correction** solver. The separate graph-level ordinary traversal still has to be installed.
4. Add an audit that checks the new interface and the dependencies of its proof. Keep the existing [double audit](Verification/SingleExponentialDoubleAudit.lean) as a reference for the more general interface.

| Outline | Existing entry point | Next construction |
| --- | --- | --- |
| 6·1, 6·17–18 | [Short-support index](GITheory/Auxiliary/SingleExponential/Forest/Short.lean), [relay](Isomorphism/SingleExponential/Auxiliary/Replay/Relay.lean), [recursion audit](Verification/SingleExponentialRecursionAudit.lean) | Account for the actual requests and local words of each ordinary instruction. |
| 6·3–5 | [Small action](GITheory/Auxiliary/SingleExponential/Central/Small.lean), [signed lifts](Isomorphism/SingleExponential/Auxiliary/Central/Signed.lean) | Construct the layers and their matrices from supplied generators, including inverse blocks and semilinear coordinates. The existence of a small action does not give its program. |
| 6·6–7, 6·15–16 | [Projection](GIReduce/Auxiliary/SingleExponential/Projection), [rectangle job](GIMachine/Auxiliary/SingleExponential/Rectangle/Job.lean), [basis operations](Isomorphism/SingleExponential/Auxiliary/Basis) | Order the projection tests, handle strict cuts, and implement the common algebra and radical layers. |
| 6·8–10 | [Operator actions](GITheory/Auxiliary/SingleExponential/Operators), [physical operators](Isomorphism/SingleExponential/Auxiliary/Operators) | Connect the effective actions, path transport and the actual row tables. Verify the representation of delayed path entries. |
| 6·11–14 | [Component data](GIMachine/Auxiliary/SingleExponential/Components), [new lifts](Isomorphism/SingleExponential/Auxiliary/Components/Next.lean) | Implement subfield synchronization, orbit batches and the return from a solved table to a restriction. |

Do not replace a lifted matrix by an arbitrary preimage. Evaluate the actual compressed local generator list and translate the target by the recorded representative. The delayed child's ambient storage in [Pending](GIMachine/Auxiliary/SingleExponential/Components/Restrict.lean) may be as large as the fourth power of the parent dimension. The [recursion charge](GITheory/Auxiliary/SingleExponential/Recursion/Delay.lean) uses the smaller comparison dimension. Keep these quantities separate.

## Ordinary experiment

The [patch](Handoff/ordinary.patch) changes only the isolated experiment. It is intentionally absent from the checked library roots. Use an unused destination outside this package.

```bash
python3 -B Handoff/ordinary.py ../M4-ordinary-work
cd ../M4-ordinary-work
GI_GIB=8 Verification/guard lake exe cache get
GI_GIB=8 Verification/guard lake --wfail build +Isomorphism.SingleExponential.Ordinary.Entry.Machine:olean
GI_GIB=8 Verification/guard lake --wfail build +Isomorphism.SingleExponential.Ordinary.Principal:olean
GI_GIB=8 Verification/guard lake env lean -j2 -DwarningAsError=true PolicyAudit.lean
```

The first command verifies 530 modified and 21 new Lean sources against [before and after hashes](Handoff/ordinary-files.tsv). It does not copy caches or mutate the base. On a cold machine, use `Verification/build --threads 2` in batches for expensive prerequisites. A downstream failure in this experiment is possible. Do not run parallel builds in separate working copies without coordinating the host memory limits.

Start with `GIReduce/Bound/SingleExponential/Ordinary/Charts.lean` and `Isomorphism/SingleExponential/Ordinary/Entry/Machine.lean` in that copy. `Frames.installedReplay` still takes `resources`. Check the row routines, active routine and auxiliary blocks. Inspect the remaining callers of `Lifted.Computes` and confirm that the selected work scale reaches the corresponding operational requests. `PolicyAudit.lean` traverses the selected implementation and rejects the direct fallback. It does not prove the execution price.

The proposed join is `GI.SingleExponential.of_physical_auxiliary` with classification factors and one physical auxiliary solver. Use the same short cells, registers, replay and solver family in the cost and correctness proofs. Work at $W=2^d$ can produce the request allowance $2^{\lceil\log_2(d+2)\rceil^2}$ within a fixed power of $W$. The factorial enumeration allowance cannot be charged to $W$ on this route.

## Verification before handing back

Keep new Lean code in English. Use the smallest faithful imports. After checking each new module, regenerate the library imports with `Verification/entrypoints`, check `Verification/coverage --check`, and run [Handoff/check](Handoff/check). The latter reuses the cache. It checks the named intermediate results and the restored M3 evidence. It does not certify a finished M4 endpoint.

For a milestone claim, separately check the expanded theorem type, inspect the program and run `#print axioms` and a transitive dependency audit on the final theorem itself. Allow only `propext`, `Classical.choice` and `Quot.sound` as foundational axioms. Keep classification explicit in the statement. Follow the final build and independent review steps in [PLAN-M4.md](PLAN-M4.md).
