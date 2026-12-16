import Isomorphism.First.Quartic.LowerOps.Trial

/-!
# Branching on a projected transporter

A failure returns a fixed payload. A success exposes the original
representative through the equality witnessing the branch. The
caller may keep an additional input word for the reply pass.
-/

namespace GI.Quartic.Table.Lower.TrialWords

open GI.RAM GI.RAM.Formula

variable {r : Tables.Rates} {H : Header r} {α : Type} {Γ : Context α}

theorem branch (x : α → Round r) (src : Word Γ (fun i => (x i).input H))
    {a b : ∀ i, (x i).Parent} (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) {f y : α → Bits} {v : Bits} (hy : Word Γ y)
    (zero : ∀ i, (x i).align (a i) (b i) = none → f i = v)
    (ok : ∀ {β : Type} {Δ : Context β} (u : β → α)
      (t : ∀ l, GeneratorCoset (x (u l)).j.x.acting),
      Word Δ (fun l => (x (u l)).input H) →
      Num Δ (fun l => (a (u l)).val) → Num Δ (fun l => (b (u l)).val) →
      Word Δ (fun l => y (u l)) →
      (∀ l, (x (u l)).align (a (u l)) (b (u l)) = some (t l)) →
      Word Δ (fun l => f (u l))) :
    Word Γ f := by
  let q := fun i => (x i).align (a i) (b i)
  let good := fun i => (q i).isSome = true
  have visible := align x src (a := a) (b := b) ha hb
  have hg : Num Γ (fun i => First.Image.bit (good i)) := by
    apply (visible.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    unfold good q
    cases (x i).align (a i) (b i) with
    | none => exact (First.Image.bit_false (by simp)).symm
    | some t => exact (First.Image.bit_true rfl).symm
  apply First.Image.cases_word hg
  · let u := @Subtype.val α good
    let t := fun l : Subtype good => (q l.val).get l.property
    exact ok u t (src.reindex u) (ha.reindex u) (hb.reindex u) (hy.reindex u)
      (fun l => (Option.some_get l.property).symm)
  · apply (Word.const _ v).congr
    intro l
    apply (zero l.val _).symm
    exact Option.not_isSome_iff_eq_none.mp l.property

end GI.Quartic.Table.Lower.TrialWords
