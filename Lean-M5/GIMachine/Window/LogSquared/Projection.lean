import GIMachine.Window.LogSquared.Reach
import GIReduce.Bound.LogSquared.Residual

/-!
# One prepared direct solver for the marked wreath actions

Only the packed request is the input of this command. The projection
dispatcher retains a separate charge for packing and recovering cosets.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquared
open GI.LogSquared.Project (points request Residual)

theorem projection {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (k e a b : ℕ) :
    ∃ (D : Direct 1) (code : Program) (i l : ℕ),
      (∀ d (t : TopQuestion d) (hs : points t ≤ d),
        let x := request t hs
        ∀ s : State, s.reg 0 = x.payload.encode → Window.scratch k s →
          RunsTo code s (s.set 0 (x.encodeReply (D.answer x))) (scale d ^ D.fee)) ∧
      (∀ d j (R : Residual d j), R.Correct → R.Priced a b →
        (R.extend D e).Correct ∧ (R.extend D e).Priced i l) := by
  obtain ⟨D,code,hc⟩ := leaf h k 1 (by decide)
  refine ⟨D,code,0+((D.fee+0)+a),5+((0+e+1)+b+1)+1,?_,?_⟩
  · intro d t hs
    exact hc d (request t hs) (by
      rw [pow_one]
      exact hs.trans (Nat.le_add_right _ _))
  · exact fun _ _ R hr hp => ⟨R.correct D e hr,R.priced D e hp⟩

end GI.RAM.LogSquaredWindow
