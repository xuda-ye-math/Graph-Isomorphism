import GIReduce.Abelian.Types.Ordinary.Quartic.Paid
import GIReduce.Bound.Height.Joined.Quartic.Expanded

/-!
# Child costs during a joined comparison

Neither the tests that precede a call nor the decoding that follows it
can decrease the charge already paid to a recursive child. These two
facts suffice for the common alignment call and its two continuations.
-/

noncomputable section

namespace GI.Tasks.Branch.Fragment

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    {go : D.Calls (fun q : R.Request c => q.val.Reply) y}
    {α β : Type} {mass firstWork firstCalls work calls eqns : ℕ}
    {good : α → Prop} {done : β → Prop} {guard : Prop} {f : R.ShortAnswers c}

theorem Pays.price {P : Fragment go α good guard mass eqns work calls}
    (h : P.Pays f) {w c : ℕ} (hw : work ≤ w) (hc : calls ≤ c) :
    (P.price hw hc).Pays f := h

theorem Pays.adapt {P : Fragment go α good guard mass eqns work calls}
    (h : P.Pays f) {mass' eqns' : ℕ} {guard' : Prop}
    (hg : guard' → guard) (hm : mass ≤ mass') (he : eqns ≤ eqns') :
    (P.adapt hg hm he).Pays f := h

theorem Pays.finish {P : Fragment go α good guard mass eqns work calls}
    (h : P.Pays f) (recover : α → β) (fee : ℕ) (he : ∀ z, good z → done (recover z)) :
    (P.finish recover fee he).Pays f := by
  intro q hq
  unfold Branch.Fragment.finish
  dsimp only
  rw [Query.localCost_bind]
  exact (h q hq).trans (Nat.le_add_right _ _)

theorem pays_afterLocal (test : R.ShortProgram c α) (good : α → Prop)
    (ok : ∀ f, ValidShort f test → good (test.run f))
    (bound : ∀ f, test.localCost f ≤ firstWork ∧ (test.requests f).length ≤ firstCalls)
    (next : ∀ v : α, Fragment go β (fun w => good v → done w) True mass 0 work calls)
    (h : (next (test.run f)).Pays f) :
    (afterLocal go test good ok bound next).Pays f := by
  intro q hq
  unfold afterLocal
  dsimp only
  rw [Query.localCost_bind]
  exact (h q hq).trans (Nat.le_add_left _ _)

theorem pays_locallyDone (w : β) (hw : done w) :
    (locallyDone (mass := mass) (work := work) (calls := calls) go w hw).Pays f :=
  fun _ h => (List.not_mem_nil h).elim

end GI.Tasks.Branch.Fragment
