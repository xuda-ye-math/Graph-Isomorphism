import GIReduce.LogSquared.Positions.FrameConclusion
import GITheory.LogSquared.Positions.Fourteen

/-!
# Frame separation under the solvability of finite simple outer groups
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
theorem separation_of_outer (ho : Simple.OuterSolvable.{0})
    (Y : Subgroup G) [Group.IsPerfect Y] (hc : A.Central) (hm : A.movement Y ≤ 4*r)
    {R : Type} [Ring R] [Finite R] (M : UnitSection G R)
    (h : ∀ x ∈ A.catalogue.rows r 14, ∀ y ∈ Y,
      (M.s y : R) ∈ M.span (listGroup (A.rowList D x s))) :
    ∀ y ∈ Y, ∃ u : M.Bˣ, (M.s y : R) = ((u : M.B) : R) :=
  A.scanned_separation D s hs Y hc (A.fourteen_of_outer ho) hm M h

include hs in
theorem separation_of_cutoff {b : ℕ} (ho : Test.LargeOuter b)
    (Y : Subgroup G) [Group.IsPerfect Y] (hc : A.Central) (hm : A.movement Y ≤ 4*r)
    {R : Type} [Ring R] [Finite R] (M : UnitSection G R)
    (h : ∀ x ∈ A.catalogue.rows r (max 14 (2*b)), ∀ y ∈ Y,
      (M.s y : R) ∈ M.span (listGroup (A.rowList D x s))) :
    ∀ y ∈ Y, ∃ u : M.Bˣ, (M.s y : R) = ((u : M.B) : R) :=
  A.scanned_separation D s hs Y hc (fun _ => tuple_of_cutoff ho) hm M h

end Named

end GI.LogSquared.Positions
end

