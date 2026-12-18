import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Plan
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Solver
import Isomorphism.Quartic.Model.Reduced.Execution
import Isomorphism.Enumeration.Evaluator

/-!
# Installation at the joint coordinate chart

All three computations below are uniform bit programs. The lifted
table operates on the original cover. The two formulas for a chief
factor present its ordered label action and answer one ordered fixed
row. Their composition computes every entry, including the action
needed to move the second vector into that row.
-/

namespace GI.Enumeration

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

/-- The coordinate plan is fixed here. The public theorem supplies these
three implementations before instantiating the graph interface. -/
theorem of_implementations (main : GI.CFSG.Factors)
    (table : GI.Quartic.TableRAM.Lifted.Computes)
    (fixed : FixedVisible) (labels : LabelsVisible) :
    UniformEnumerationGI :=
  GI.Quartic.Model.Reduced.Installed.enumeration_of_execution main table
    (render fixed labels)

/-- The concrete lifted solver performs the hidden-kernel reconstruction
for the original cover. Only the two ordered chief formulas remain. -/
theorem of_chief_formulas (main : GI.CFSG.Factors)
    (fixed : FixedVisible) (labels : LabelsVisible) :
    UniformEnumerationGI :=
  of_implementations main GI.Quartic.TableRAM.Lifted.computes fixed labels

end GI.Enumeration
