import GITheory.Group.Classification.Exceptional
import GITheory.Group.Chevalley.Model
import GITheory.Group.Ree.Order

/-!
# A structural input without exceptional order formulas

The bounded exceptional alternatives accept the explicit Suzuki
and small Ree families and a uniform matrix test. For the latter,
only one pair of opposite long-root groups has to be exhibited.
There is no assertion here that these alternatives are exhaustive.
-/

namespace GI.Simple

universe u

def ExceptionalMatrix (T : Type u) [Group T] : Prop :=
  Nat.card T ≤ 2^248 ∨ SuzukiFamily.{u,0} T ∨ SmallRee.{u,0} T ∨
    AdjointMatrix.{u,0} T (248^2)

theorem ExceptionalMatrix.bounded {T : Type u} [Group T] (h : ExceptionalMatrix T) :
    BoundedRoot.{u,0} T (248^2) := by
  rcases h with h|h|h|h
  · exact (BoundedRoot.of_small h).mono (by decide)
  · exact h.bounded.mono (by decide)
  · exact h.bounded.mono (by decide)
  · exact h.bounded

theorem ExceptionalMatrix.sizeCase {T : Type u} [Group T] (h : ExceptionalMatrix T) :
    SizeCase T (248^2) :=
  Or.inr (Or.inr h.bounded)

/-- Combine numerical and matrix evidence for a particular group. -/
theorem SizeCase.of_mixed {T : Type u} [Group T]
    (h : NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalData T ∨ ExceptionalMatrix T) :
    SizeCase T (248^2) :=
  h.imp_right (Or.imp_right (Or.rec (fun g => g.bounded.mono (by decide))
    ExceptionalMatrix.bounded))

end GI.Simple
