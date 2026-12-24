import GIMachine.Window.LogSquared.Direct

/-!
# The visible short-domain intersection theorem

A single program returns the ordinary numbered coset, including its
generating list, on every promised instance. Its total cost pays for
both external words and the move to the machine output register.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquaredBudget

theorem standalone_price (a b e f : ℕ) :
    ∃ c j, ∀ N d T i o M, T ≤ LogSquaredBudget a b N d → M ≤ LogSquaredBudget e f N d →
      i ≤ M^5 → o ≤ M^5 →
      i + (1 + T + (10*o+3)) + o ≤ LogSquaredBudget c j N d := by
  refine' ⟨_,_,?_⟩
  rotate_left 2
  intro N d T i o M ht hm hi ho
  have h₁ := hi.trans (power hm 5)
  have h₂ := ho.trans (power hm 5)
  have move := sum (product (constant 10 N d) h₂) (constant 3 N d)
  exact sum (sum h₁ (sum (sum (constant 1 N d) ht) move)) h₂

theorem standalone {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (t : ℕ) :
    ∃ code a b, ∀ d N (x : Faithful.Input d), x.degree ≤ domain d N ^ t →
      ∃ r : x.Reply, x.Good r ∧
        RunsIn code x.payload.encode (x.encodeReply r) (LogSquaredBudget a b N d) := by
  obtain ⟨code,a,b,solve⟩ := installed h 0 t
  obtain ⟨u,v,price⟩ := standalone_price a b (2*t) (4*t+17)
  refine ⟨.seq code Window.moveResult,u,v,fun d N x hx => ?_⟩
  obtain ⟨r,hr,run⟩ := solve d N x hx
  have step := run _ rfl (Window.scratch.initial 0 x.payload.encode)
  have hi : x.payload.encode.length ≤ (x.degree+2)^5 :=
    (Nat.le_add_left _ _).trans (x.compressed_size x.compact)
  have hm := (Actual.degree_add_two x).trans (square_size x hx)
  exact ⟨r,hr,(step.seq (Window.move_result _ _)).application (State.set_here ..)
    (price N d _ _ _ _ le_rfl hm hi (x.reply_size _ hr))⟩

theorem visible {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f) (t : ℕ) :
    ∃ code a b, ∀ d N (x : Faithful.Input d), x.degree ≤ domain d N ^ t →
      ∃ r : Option (GeneratorCoset (Window.Table x.degree)),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn code x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (LogSquaredBudget a b N d) := by
  obtain ⟨code,a,b,solve⟩ := standalone h t
  refine ⟨code,a,b,fun d N x hx => ?_⟩
  obtain ⟨r,hr,run⟩ := solve d N x hx
  refine ⟨x.numberedReply r,x.visible_reply _ hr,?_,run⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  exact hr.2 u hu

end GI.RAM.LogSquaredWindow
