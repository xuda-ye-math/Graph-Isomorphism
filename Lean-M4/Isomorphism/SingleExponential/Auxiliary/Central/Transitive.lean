import Isomorphism.SingleExponential.Auxiliary.Central.Lower

/-!
# Applying all tests on a transitive prescribed family

The four extra operators are the identity, the projection onto the
original space, multiplication by the chosen generator, and the copy
arrow. Every remaining operator acts on the added space alone.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

variable (o : ∀ a, (q a).Transitive (i a)) (u : ∀ a, ((q a).enlarged (i a)).V)
    (hu : Word Γ (fun a => ((q a).enlarged (i a)).vector (u a)))
include hu

theorem control (k : Fin 4) :
    Word Γ (fun a => ((q a).enlarged (i a)).vector
      (((q a).chart (i a) (o a)).op (.inl k) (u a))) := by
  have v := h.original
  have t := h.attached i hi
  have x := v.fst t u hu
  have y := v.snd t u hu
  match k with
  | 0 => exact hu
  | 1 => exact v.pair t _ _ x t.zero
  | 2 => exact v.pair t _ _ v.zero (h.primitive i hi (fun a => (u a).2) y)
  | 3 => exact v.pair t _ _ v.zero (h.arrow i hi o (fun a => (u a).1) x)

theorem operate (l : ∀ a, Prescription.Expansion.Tests (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).expanded.number (l a)).val)) :
    Word Γ (fun a => ((q a).enlarged (i a)).vector
      (((q a).chart (i a) (o a)).op (l a) (u a))) := by
  apply (h.constant 4).branch (b := fun a => (q a).tests) l hl
  · intro β e k hk t
    let w := fun z j => ((q (e z)).enlarged (i (e z))).vector
      (((q (e z)).chart (i (e z)) (o (e z))).op (.inl j) (u (e z)))
    apply (Axes.choose k t w (fun j => (h.control i hi o u hu j).reindex e)).congr
    intro z
    dsimp only [w]
    rw [hk z]
  intro β e x hx t
  have p := h.reindex e
  have a := hi.reindex e
  have v := p.attached _ a
  have y := (h.original.snd (h.attached i hi) u hu).reindex e
  have r := p.columns _ a (fun z => (u (e z)).2) y x t
  apply (p.original.pair v _ _ p.original.zero r).congr
  intro z
  dsimp only
  rw [hx z]
  rfl

omit hu in
theorem chartInclude (w : ∀ a, (q a).P.W)
    (hw : Word Γ (fun a => (q a).original.vector (w a))) :
    Word Γ (fun a => ((q a).enlarged (i a)).vector
      (((q a).chart (i a) (o a)).includeMap (w a))) :=
  h.original.pair (h.attached i hi) w (fun _ => 0) hw (h.attached i hi).zero

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
