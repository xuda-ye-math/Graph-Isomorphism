import GIReduce.Bound.LogSquared.Chief.Walk

/-!
# From one traversal to every plain projection question

The packed cover is built just once. A charge for each probe and
each level is already included in the number returned by the walk.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated
variable {l r : ℕ}

variable (S : Access d j k l a b) (e : ℕ)

def one : Listed.One d j where
  run _ x hs he _ :=
    let r := walk S hs he e (B := Slice.start x.J) le_rfl (Chain.build _ _ le_rfl)
    (x.finishPairs r.data,r.data.visits)

theorem one_correct : (one S e).Correct := by
  intro n x hs he _
  exact (walk S hs he e (B := Slice.start x.J) le_rfl (Chain.build _ _ le_rfl)).finish

theorem one_priced :
    (one S e).Priced (levelA k S.block.fee a e) (3 + levelB k S.block.fee b e) := by
  intro n x hs he hq
  let P := Chain.build (Listed.limit d n k) (Slice.start x.J) le_rfl
  have hl := P.levels_bound.trans (levels hs)
  have hw := (walk_cost S hs he le_rfl e P hq).trans (product hl le_rfl)
  rw [Nat.zero_add] at hw
  exact hw

variable (hd : 5 ≤ d) (R : Access d (j+3) k l a b)

def plain : Cyclic.Plain d j := Listed.One.plain hd (one R e) e

theorem correct : (plain e hd R).Correct := Listed.One.correct hd _ e (one_correct R e)

def priceA (k c a e : ℕ) := levelA k c a e
def priceB (k c b e : ℕ) := 198 * (3 + levelB k c b e) + e + 1

theorem priced :
    (plain e hd R).Priced (priceA k R.block.fee a e) (priceB k R.block.fee b e) :=
  Listed.One.priced hd _ e (one_priced R e)

end GI.LogSquared.Chief
