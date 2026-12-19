import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Padded
import Isomorphism.SingleExponential.Projection.Synchronization
import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilRead
import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Implement
import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingDispatch
import Isomorphism.SingleExponential.Consequences

/-!
# Synchronization on the charged input

Check both ways of counting a single failed large level. The number of
pairs is measured before taking the eighth root. Every field branch
counts as a separate call. The final dimension bound uses the input
allowance m, even if the subfield procedure first squared the number of
leaves. The two radical tables and the large-level procedure are closed
programs. The last example isolates the small-root interface.
-/

set_option autoImplicit false

namespace GI.Verification.SingleExponentialSynchronization

open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.RAM.Auxiliary.SingleExponential.Components

example : Arrows.BranchProgram.Renders (Arrows.fromPencil Arrows.pencilProgram) :=
  Arrows.fromPencil_renders _ Arrows.pencilRead

example : Part.ThinFailed.Renders
    (Part.thinFailed (Arrows.fromPencil Arrows.pencilProgram) (le_refl 32)) :=
  Part.thinFailed_renders _ (Arrows.fromPencil_renders _ Arrows.pencilRead) _

example {c : ℕ} (hc : 10 * largeLevelC + 14 ≤ c)
    (small : Part.Pencils c largeLevelC) (hs : small.Renders) :
    GI.RAM.Auxiliary.SingleExponential.Physical
      (GI.SingleExponential.pencilSolver hc small Arrows.pencilProgram) :=
  GI.SingleExponential.pencilSolver_physical _ _ _ hs Arrows.pencilRead

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra Ideals Aggregate
open GI.RAM.Auxiliary.SingleExponential.Components.Arrows
open GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

/-- Check the count and dimension on the scheduled jobs themselves.
Here M is the parent dimension, so its working allowance is M - 1. -/
theorem actual_parent_price {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)
    {M c : ℕ} (hc : 32 ≤ c)
    (b : Tree.SquarePaid A (Fintype.card X) (M - 1)) (hs : 1 ≤ Fintype.card X) :
    let v := schedule q A B (fromPencil pencilProgram) hc b hs
    v.n = 2 ^ (2 * Fintype.card X) * (B.F.deck.size * B.F.deck.size) ∧
    v.n ≤ B.F.deck.size ^ 3 ∧ v.n ≤ eighthRoot B.F.deck.size ^ 32 ∧
    ∀ j, B.F.deck.size * (v.job j).dimension ^ 16 ≤ (M - 1) ^ 16 ∧
         v.t * (v.job j).dimension ^ 2 ≤ (M - 1) ^ 2 := by
  let v := schedule q A B (fromPencil pencilProgram) hc b hs
  refine ⟨rfl, ?_, large_level_field_count hs B.F.big le_rfl, ?_⟩
  · have two : 2 ^ (2 * Fintype.card X) ≤ B.F.deck.size :=
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ largeLevelC))).trans B.F.big
    exact (Nat.mul_le_mul_right (B.F.deck.size * B.F.deck.size) two).trans_eq (by ring)
  · intro j
    obtain ⟨n, hn, ht⟩ := b.total
    have h := padded_level hs ht hn B.F.pow7 (v.request j).size B.F.big hc
    exact ⟨h.2.1, h.2.2.2.2⟩

#print axioms actual_parent_price
#print axioms padded_level
#print axioms GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.implement_word
#print axioms Arrows.radicalRead
#print axioms Arrows.pencilRead
#print axioms Arrows.fromPencil_renders
#print axioms Part.blockTable_renders
#print axioms Part.centerTable_renders
#print axioms Part.movingDelivered
#print axioms Part.synchronize_renders
#print axioms Part.thinFailed_renders
#print axioms GI.SingleExponential.pencilSolver_physical
#print axioms GI.UniformSingleExponentialGI.regression

end GI.Verification.SingleExponentialSynchronization
