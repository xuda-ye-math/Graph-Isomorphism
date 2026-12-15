import GIMachine.First.Atom.General.Node

/-!
# Independent checks of the general node specialization

The exposed selector needs a single extra parameter fixed to zero.
The node version takes only the degree and the two original lists.
-/

namespace GI.Verification.GeneralNodeAudit

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.Formula GI.Tables.Fixed

theorem mark (v : View) [Nontrivial v.G] (s : List v.G) (hs : listGroup s = ⊤)
    (d : ℕ) (y : v.G) :
    General.faithfulSelector.accept v s hs d y ↔ (v.D.faithfulAtom s hs).val = y := Iff.rfl

theorem quotient
    (solve : ∀ (C : General.Selector) {β : Type} {Δ : Context β} (w : β → View)
      (l : ∀ a, List (w a).G) (hl : ∀ a, listGroup (l a) = ⊤)
      {R : β → Type} [∀ a, Group (R a)] [∀ a, Nontrivial (R a)]
      (q : ∀ a, (w a).G →* R a) (hq : ∀ a, Function.Surjective (q a))
      (u : ∀ a, List (w a).G) (hu : ∀ a, listGroup (u a) = (q a).ker)
      (d : β → ℕ)
      (y : ∀ a, ((w a).D.expose (l a) (hl a) (q a) (hq a) (u a) (hu a)).A),
      (∀ a, C.chosen ((w a).D.expose (l a) (hl a) (q a) (hq a) (u a) (hu a)) (d a) (y a)) →
      Num Δ (fun a => (w a).n) →
      Word Δ (fun a => (Codec.permutation (w a).n).list.put ((l a).map (w a).act)) →
      Word Δ (fun a => (Codec.permutation (w a).n).list.put ((u a).map (w a).act)) →
      Num Δ d → Word Δ (fun a => (Codec.permutation (w a).n).put ((w a).act
        (((w a).D.expose (l a) (hl a) (q a) (hq a) (u a) (hu a)).lift (y a)))))
    {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)] [∀ a, Nontrivial (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n))
    (hg : Word Γ (fun a => (Codec.permutation (v a).n).list.put ((s a).map (v a).act)))
    (hu : Word Γ (fun a => (Codec.permutation (v a).n).list.put ((t a).map (v a).act))) :
    Word Γ (fun a => (Codec.permutation (v a).n).put ((v a).act
      ((v a).D.atom (s a) (hs a) (φ a) (hφ a) (t a) (ht a)).val)) :=
  General.atom solve v s hs φ hφ t ht hn hg hu

theorem expanded (solve : General.Selecting)
    {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (B U : ∀ a, Node (x a))
    (h : ∀ a, (B a).group < (U a).group)
    (hn : Num Γ (fun a => (x a).b))
    (hb : Word Γ (fun a => (Codec.permutation (x a).b).list.put
      ((B a).gens.map (x a).P.subtype)))
    (hu : Word Γ (fun a => (Codec.permutation (x a).b).list.put
      ((U a).gens.map (x a).P.subtype))) :
    Word Γ (fun a => (Codec.permutation (x a).b).put
      ((B a).findAtom (U a) (h a)).elem.val) :=
  (General.finder solve).find x B U h hn hb hu

#print axioms General.faithfulSelector
#print axioms General.atom
#print axioms General.visible
#print axioms General.lifted
#print axioms General.generators
#print axioms General.finder
#print axioms mark
#print axioms quotient
#print axioms expanded

end GI.Verification.GeneralNodeAudit
