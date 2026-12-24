import GIReduce.Bound.LogSquared.Central.Reserve
import GIReduce.Bound.LogSquared.Central.Return
import GIReduce.Bound.LogSquared.Affine.Simple

/-!
# Ordinary transport from terminal projective comparisons

One chain is built before the row pairs are formed. Its assembly
certificate applies to the common child of every cell.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}


variable {b s : ℕ} {main : CFSG} (D : Projective main d k r a b) (B : Cyclic.Block)

def costA (k c a : ℕ) := scanA k + finalA k c a
def costB (k c b : ℕ) := scanB k + finalB k c b + 1

theorem terminal [DecidableEq P] (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Ends main (chain N main r hs hn).result :=
  ends main r N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

def ordinary : Affine.Ordinary d k where
  run F h u hn hs v w :=
    let t := chain F main r hs hn
    let z := finish D t.result h u (terminal F hs hn) v w B hs
    ⟨z.answer,z.exact,reserve t + z.charge⟩

theorem ordinary_rate : Affine.Rate (ordinary D B) (costA k B.fee a) (costB k B.fee b) := by
  intro p s hp P fp dp F h u hn hs v w
  let t := chain F main r hs hn
  exact LogSquaredBudget.sum (reserve_bound h t)
    (finish_bound D t.result h u (terminal F hs hn) v w B hs)

end GI.LogSquared.Central
