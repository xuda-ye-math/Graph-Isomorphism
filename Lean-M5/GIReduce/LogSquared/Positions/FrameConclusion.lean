import GIReduce.LogSquared.Positions.FrameSearch
import GITheory.LogSquared.Positions.Support

/-!
# The actual scanned tests suffice for algebraic separation
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Named
variable {G X I : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (A : Named G I) [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (D : Domain G X)
variable [Fintype I] (s : List G) (hs : listGroup s = ⊤)

open GI.Position
variable [DecidableEq I] {r : ℕ}

include hs in
theorem scanned_separation {m : ℕ} (Y : Subgroup G) [Group.IsPerfect Y]
    (hc : A.Central) (ht : A.tupleBound m) (hm : A.movement Y ≤ 4*r)
    {R : Type} [Ring R] [Finite R] (M : UnitSection G R)
    (h : ∀ x ∈ A.catalogue.rows r m, ∀ y ∈ Y,
      (M.s y : R) ∈ M.span (listGroup (A.rowList D x s))) :
    ∀ y ∈ Y, ∃ u : M.Bˣ, (M.s y : R) = ((u : M.B) : R) := by
  have : Finite G := Finite.of_injective _ D.faithful
  apply A.frame_separation Y hm hc ht M
  intro x hx
  have e := h x ((A.catalogue.rows_iff r m x).mpr hx)
  rwa [A.rowList_eq,hs,top_inf_eq] at e

end Named

end GI.LogSquared.Positions
end

