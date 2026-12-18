import Isomorphism.First.Caller.Primitive.Program
import Isomorphism.First.Caller.Adjusted.Wrapper

/-!
# Audit of the selector and adjusted service

The source code exposes the three pending machine operands. No abstract
primitive service or independent execution for the unselected case is
required for any given input.
-/

noncomputable section

namespace GI.Verification.FirstSplitAudit

open GI.RAM GI.Tables GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers

variable {deg k a : ℕ} {r : Rates} {aut : Primitive.AutFamily a}
    (J : FinderRoutine) (Y : Primitive.AffineBlock deg k r aut)
    (Z : Primitive.DirectBlock deg k r aut)

theorem residual :
    ∃ B : ResidualBlock deg k (Primitive.services r aut),
      B.code = AdjustedBlock.program deg (Primitive.program deg J Y.code Z.code) :=
  ⟨(Primitive.adjusted J Y Z).residual,rfl⟩

#print axioms First.Cap.Header.build
#print axioms imageRoutine
#print axioms abelianRoutine
#print axioms Primitive.choose_compact
#print axioms Primitive.choose_run
#print axioms Primitive.choose_requests
#print axioms Primitive.choose_cost
#print axioms Primitive.adjust_size
#print axioms Primitive.threshold_size
#print axioms Primitive.selector_run
#print axioms Primitive.specification
#print axioms Primitive.branch_run
#print axioms Primitive.adjusted
#print axioms Primitive.adjusted_code
#print axioms residual

end GI.Verification.FirstSplitAudit
