import Isomorphism.SingleExponential.Auxiliary.Central.OrbitFamily
import Isomorphism.SingleExponential.Auxiliary.Central.SumOver

/-!
# Applying the combined prescribed rule

The orbit tags give diagonal masks on entire orbit summands.
The other labels act simultaneously on all summands. The argument
action fixes the tags and permutes the remaining labels.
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

theorem bits : Axes.Visible Γ (fun a => (q a).K) (fun a => Axes.fin (q a).width) :=
  ⟨h.base,h.width⟩

theorem permutation (g : ∀ a, (q a).v.G)
    (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (l : ∀ a, (q a).Arg) (hl : Num Γ (fun a => ((q a).arguments.number (l a)).val)) :
    Num Γ (fun a => ((q a).arguments.number ((q a).action.act (l a) (g a))).val) := by
  apply h.bits.mapRight (b := fun a => (q a).expanded) l hl
    (fun a x => (Prescription.Expansion.action (q a).v.act).act x (g a))
  intro β e x hx
  exact (h.reindex e).expandedMove _ (Word.reindex hg e) x hx

theorem action (g : ∀ a, (q a).v.G)
    (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (d : ∀ a, (q a).domain.V) (hd : Word Γ (fun a => (q a).domain.vector (d a))) :
    Word Γ (fun a => (q a).domain.vector ((q a).recipe.action.act (g a) (d a))) := by
  have v : Scan.Table Γ (fun a => (q a).v.act (g a)⁻¹) :=
    Word.congr (hg.inv h.degree) fun _ => by simp only [map_inv]
  apply h.arguments.write (fun a => (q a).recipe.action.act (g a) (d a))
  intro β Δ e r x hx
  have t := h.pull e r.port r.value
  have m := t.permutation (fun z => (g (e z))⁻¹) (Word.pull v e r.port r.value) x hx
  exact t.arguments.value (fun z => d (e z)) (hd.pull e r.port r.value) _ m

variable (v : ∀ a, (q a).result.V) (hv : Word Γ (fun a => (q a).result.vector (v a)))
include hv

theorem mask (l : ∀ a, Fin (q a).width) (hl : Num Γ (fun a => (l a).val)) :
    Word Γ (fun a => (q a).result.vector ((q a).operator (.inl (l a)) (v a))) := by
  apply h.parts.pack (fun a => (q a).operator (.inl (l a)) (v a))
  intro β Δ e r x hx
  have t := h.pull e r.port r.value
  have u := t.tag x hx (fun z => l (e z)) (hl.pull e r.port r.value)
  have w := t.parts.get (fun z => v (e z)) (hv.pull e r.port r.value) x hx
  apply (Word.iteEq u (Num.const _ 1) w (t.space x hx).zero).congr
  intro z
  change (if bit ((q (e z)).tag (x z) (l (e z)) = true) = 1 then _ else _) =
    ((q (e z)).space (x z)).vector
      (if (q (e z)).tag (x z) (l (e z)) then v (e z) (x z) else 0)
  by_cases ht : (q (e z)).tag (x z) (l (e z)) = true <;> simp [ht,bit]

theorem simultaneous (l : ∀ a, Prescription.Expansion.Tests (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).expanded.number (l a)).val)) :
    Word Γ (fun a => (q a).result.vector ((q a).operator (.inr (l a)) (v a))) := by
  apply h.parts.pack (fun a => (q a).operator (.inr (l a)) (v a))
  intro β Δ e r x hx
  have t := h.pull e r.port r.value
  have w := t.parts.get (fun z => v (e z)) (hv.pull e r.port r.value) x hx
  exact (t.sub x hx).operate _ (t.baseIndex x hx) (fun z => (q (e z)).partition.transitive (x z))
    (fun z => v (e z) (x z)) w (fun z => l (e z)) (hl.pull e r.port r.value)

theorem operator (l : ∀ a, (q a).Arg)
    (hl : Num Γ (fun a => ((q a).arguments.number (l a)).val)) :
    Word Γ (fun a => (q a).result.vector ((q a).operator (l a) (v a))) := by
  apply h.bits.branch (b := fun a => (q a).expanded) l hl
  · intro β e j hj t
    apply ((h.reindex e).mask _ (hv.reindex e) j t).congr
    intro z
    dsimp only [Function.comp_apply]
    rw [hj z]
  intro β e x hx t
  apply ((h.reindex e).simultaneous _ (hv.reindex e) x t).congr
  intro z
  dsimp only [Function.comp_apply]
  rw [hx z]

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
