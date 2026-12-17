import GIMachine.Quartic.Aligned.Joined.Header

/-!
# Framing the successful comparison result

The tag on an empty answer is copied. A successful reply keeps the
ready packet and the decoded coset. The original wire is recovered
by deleting the frame and retaining the tag on positive answers.
-/

namespace GI.RAM.QuarticJoined

open Formula First GI.Faithful GI.Faithful.Linked

def insert (ready w : Bits) :=
  if w.headD false then true :: (Driver.frame ready ++ w.drop 1) else [false]

theorem insert_eq {d n : ℕ} {G : Type} [Group G] (M : Numbered d n G) (ready : Bits)
    (w : Answer G) : insert ready (reply M w) = retained M ready w := by
  cases w <;> rfl

theorem insert_word {α : Type} {Γ : Context α} {r w : α → Bits}
    (hr : Word Γ r) (hw : Word Γ w) : Word Γ (fun a => insert (r a) (w a)) :=
  hw.iteTop ((Word.bit _ true).append
    ((Quartic.Aligned.Common.Fields.frame_word hr).append (hw.drop (Num.const _ 1))))
    (Word.bit _ false)

end GI.RAM.QuarticJoined
