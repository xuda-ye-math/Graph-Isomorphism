import GIReduce.Bound.LogSquared.Central.Scalar

/-!
# Pricing one return through all induced rows

There are quadratically many cell charges, one diagonal charge at
the induced width, and scalar tests at the smaller digit width.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] {s b : ℕ} {main : CFSG}
variable (D : Projective main d k r a b) (C : Compact N r)
    (h : N.Envelope k s) (u : Chief.FromCover N s) (e : Ends main C) (v w : N.V)
open GI.LogSquaredBudget (sum product power)
variable (B : Cyclic.Block)

theorem aligned_cost : (aligned D C h u e v w B).2 ≤
    LogSquaredBudget (testA (degree k) B.fee) (testB (degree k) B.fee) s d := by
  rw [aligned]
  cases allowed D C h u e v w with
  | none => exact Nat.zero_le _
  | some z => exact rate B (degree k) d s (short C h) _ _

def finalA (k c a : ℕ) := 1*k*2+a + testA (degree k) c + digitA k c
def finalB (k c b : ℕ) := 2*k*2+b + testB (degree k) c + 1 + digitB k c + 1

theorem finish_bound (hs : N.action.Simple) :
    (finish D C h u e v w B hs).charge ≤
      LogSquaredBudget (finalA k B.fee a) (finalB k B.fee b) s d := by
  have ht := (total_bound D C h u e v w).trans
    (product (power (dimension h) 2) (le_refl (LogSquaredBudget a b s d)))
  exact sum (sum ht (aligned_cost D C h u e v w B))
    (adjustment C v w B hs h _ (aligned_exact D C h u e v w B))

end GI.LogSquared.Central
