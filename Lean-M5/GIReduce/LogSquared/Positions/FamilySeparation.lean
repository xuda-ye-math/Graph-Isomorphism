import GIReduce.LogSquared.Positions.OuterSeparation
import GITheory.LogSquared.Positions.FamilyCutoff

/-!
# Frame separation with a fixed tuple length under the classification cover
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
variable [DecidableEq I] [∀ i, Finite (A.E i)] {r : ℕ}

include hs in
theorem separation_of_cfsg (hcfsg : CFSG)
    (Y : Subgroup G) [Group.IsPerfect Y] (hc : A.Central) (hm : A.movement Y ≤ 4*r)
    {R : Type} [Ring R] [Finite R] (M : UnitSection G R)
    (h : ∀ x ∈ A.catalogue.rows r Test.familyCap, ∀ y ∈ Y,
      (M.s y : R) ∈ M.span (listGroup (A.rowList D x s))) :
    ∀ y ∈ Y, ∃ u : M.Bˣ, (M.s y : R) = ((u : M.B) : R) :=
  A.separation_of_cutoff D s hs (Test.large_of_cfsg hcfsg) Y hc hm M h

end Named

end GI.LogSquared.Positions
end


