import Isomorphism.LogSquared.RowPlay

/-!
# A single charge for entries and all reached matching calls
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.LogSquared.Models

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Matching
namespace Native
variable [Nontrivial N.V] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (hd : 5 ≤ d) (x : N.VectorPair) {b : ℕ} (L : MatchTable.Local (joined C c main) b)

variable (f : Matching.Replies d)

def rowA (a i : ℕ) := i + totalA Matching.rates a
def rowB (z l : ℕ) := l + totalB Matching.rates (packetPower (132+widthPower)) z + 1

theorem row_total {m a z i l : ℕ} (hm : rowSize N ≤ m)
    (h : MatchTable.entryWork (joined C c main) x L ≤ LogSquaredBudget i l m d)
    (cost : Faithful.Internal d → ℕ)
    (hc : ∀ j, Matching.Reached d (Fintype.card P) j → cost j ≤ LogSquaredBudget a z m d) :
    (runRows C c main hd x L).totalCost f cost ≤
      LogSquaredBudget (rowA a i) (rowB z l) m d := by
  have hs := (row_packet C c main x L).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) _)
  have he := Matching.total (linearHint N) main hd (Nat.le_add_right _ _)
    (table_visible C c main x L) f hs cost hc
  rw [Query.totalCost,row_requests]
  simp only [runRows,Query.localCost,Query.localCost_bind,Nat.add_zero,Nat.add_assoc]
  exact LogSquaredBudget.sum h he

theorem row_bound {m a z i l : ℕ} (hm : rowSize N ≤ m)
    (h : MatchTable.entryWork (joined C c main) x L ≤ LogSquaredBudget i l m d)
    (cost : Faithful.Internal d → ℕ)
    (hc : ∀ j, Matching.Reached d (Fintype.card P) j → cost j ≤ LogSquaredBudget a z m d)
    (hf : ∀ j ∈ (runRows C c main hd x L).requests f, j.Good (f j)) :
    x.Good ((runRows C c main hd x L).run f) ∧
    (runRows C c main hd x L).totalCost f cost ≤
      LogSquaredBudget (rowA a i) (rowB z l) m d :=
  ⟨row_correct C c main hd x L f hf,row_total C c main hd x L f hm h cost hc⟩

end Native
end GI.LogSquared.Coordinates
end
