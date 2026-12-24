import Isomorphism.LogSquared.RowRate
import Isomorphism.LogSquared.WholeRate

/-!
# From a checked leaf ledger to a closed vector result

A leaf invokes the second structural pass for each compact intersection.
These statements apply at an external root. They do not use the leaf
to establish the correctness or termination of those very passes.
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

namespace Native
variable {a b u e f g k : ℕ} {params : Faithful.Parameters}
    (T : GI.Enumeration.Passes params d)
    (D : Direct (cutoff params.domains))
    (price : Pass.Priced T a b u e f g k) (ok : T.Correct)
variable [Nontrivial N.V] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (hd : 5 ≤ d) (x : N.VectorPair) {B : ℕ} (L : MatchTable.Local (joined C c main) B)

def value : N.Raw := (runRows C c main hd x L).run (Whole.reply T hd D)
def ledger := (runRows C c main hd x L).totalCost (Whole.reply T hd D) (Whole.cost T hd D)
def envelope (N : Frame.{0,0} p P d) (n : ℕ) := max (max d (rowSize N)) n

include ok in
theorem value_good : x.Good (value T D C c main hd x L) :=
  row_correct C c main hd x L _ fun j _ => Whole.correct T hd D ok j

include ok price in
theorem paid {i l n : ℕ}
    (h : MatchTable.entryWork (joined C c main) x L ≤ LogSquaredBudget i l n d) :
    x.Good (value T D C c main hd x L) ∧
    ledger T D C c main hd x L ≤
      LogSquaredBudget (rowA (Whole.priceA params a f g D.fee) i)
        (rowB (13 * Whole.priceB params b u e g k) l) (envelope N n) d := by
  have hm : rowSize N ≤ envelope N n := by unfold envelope; omega
  have hp : Fintype.card P ≤ envelope N n := by unfold rowSize at hm; omega
  have ht : d ≤ envelope N n := by unfold envelope; omega
  have he : LogSquaredBudget i l n d ≤ LogSquaredBudget i l (envelope N n) d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) _) _)
  exact row_bound C c main hd x L _ hm (h.trans he) _
    (Whole.reached T hd D price ok hp ht) (fun j _ => Whole.correct T hd D ok j)

end Native
end GI.LogSquared.Coordinates
end
