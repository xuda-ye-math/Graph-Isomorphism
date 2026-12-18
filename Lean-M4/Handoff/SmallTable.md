# Independent task · tables on a small faithful domain

The input and the proof obligations are in [Components/Service.lean](../GIMachine/Auxiliary/SingleExponential/Components/Service.lean). The mathematical target is [6·2, tables](../Pseudo-Proofs/6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::tables). This is an implementation proposal. The solver is open at this checkpoint.

## Deliverable

Construct a term of type `GI.RAM.Auxiliary.SingleExponential.SmallTable.Solver`. Start in new modules under `GIReduce/Auxiliary/SingleExponential/SmallTable` and `Isomorphism/SingleExponential/Auxiliary/SmallTable`. Keep the service file unchanged unless an interface change is justified and coordinated.

| Field | Required proof |
| --- | --- |
| `run` | For each problem, return an option containing a generator list and a representative. |
| `good` | The answer represents the entire solution set and satisfies `q.t.Good q.s`. |
| `physical` | From `Visible Γ q`, compute exactly the word of the same `run` in the faithful numbering. Cell lookup must work after a context extension. |

The number $s$ is the degree of the faithful permutation representation. The row count can be much larger. A fixed power of $2^s$ and polynomial work in the explicit data are available. There is no input bound of the form $|G|\leq 2^{O(s)}$. Avoid invoking the M4 auxiliary solver in this service. Such a call could make the component solver circular.

## Proposed construction

1. For $s=0$, faithfulness forces a subsingleton group. Test all diagonal cells for presence. Use the trivial coset with an empty generator list on success. The empty row set should succeed. Verify the actual word in both branches.
2. For $s>0$, use the given faithful representation to make a numbered group with degree parameter $s$. Form `Fixed.Scope.self`. Normalize the cells with [shrinkWord](../Isomorphism/First/Quartic/First/Linear/Jobs/Table/Intersection.lean). The input allows $(s+1)^2$ generators, whereas the inner bound uses $s^2$. Compress the two generator actions together, using [adjusted lists](../GIMachine/First/Adjusted/Reduction.lean) and [their columns](../GIMachine/First/Adjusted/Columns.lean).
3. Take the singleton layer of the faithful action. Use [Layer.order_by](../GITheory/Table/Label/Local.lean) with a singleton codomain for the local group. Form [Copies.layer](../GIReduce/Table/Quartic/Copies.lean) with $s$ extra copies. There are $(s+1)s$ child positions but only $s$ parents. Try the listed policy with width zero, since local order is one. Prove that the split allowance is $2^{3s}=(2^s)^3$. Distinguish the policy width from the number of copies.
4. Use [Orbit.solve](../GIReduce/Table/Label/Induced.lean) and [its cost theorem](../GIReduce/Table/Label/InducedPrice.lean). Prove every request has one block and trivial extra group via [OnlyPairs.induced](../GIReduce/Table/Quartic/Ordinary.lean) and [OnlyPairs.ordinary](../GIReduce/Table/Quartic/Pairs.lean). Avoid any branch that exponentiates the enlarged child degree.
5. Specialize [intersection](../GIReduce/Position/Equalizer/Intersect.lean) to the numbered action with trivial local groups. The extra fixed point gives degree $1+s$. For [listed evaluation](../Isomorphism/First/Quartic/Projection/Listed/Compute.lean) a budget $2\cdot 2^s$ is visible. Follow [the existing equalizer computation](../Isomorphism/First/Quartic/Ordinary/Elementary/External/Mixed/Equalizer/Compute.lean) and [padded requests](../Isomorphism/First/Quartic/First/Linear/Jobs/Table/Wreath.lean). Verify that the returned word agrees with `Solvable.reply` after projecting the representative and compressing the generators.
6. Replay the [cluster solver](../Isomorphism/First/Quartic/First/Linear/Jobs/Table/Label/Clusters/Program.lean) with the full active set. Use [copy coordinates](../GIMachine/First/Quartic/Radical/Copies.lean) and the [upper composition](../Isomorphism/First/Quartic/First/Linear/Jobs/Table/Lifted/Upper.lean) as implementation references. For each intersection the intended script is empty, with the answer produced locally. Check the termination bit and extract the actual answer word.

## Acceptance checks

Exercise zero letters, no rows, missing diagonal cells, repeated generators, and far more rows than faithful letters. Show that the ordered result agrees with the word produced by the implementation. Add an audit of the solver term, including transitive axiom dependencies. Report the new module names and the exact type that the caller should import.
