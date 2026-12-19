import Isomorphism.SingleExponential.Auxiliary.Central.Spaces

/-!
# Transport between prescribed blocks

Compute the field change and the right matrix on each source
coordinate. An outward and return trip multiplies the source by a
single unit. Reading it on the constant vector gives the correction
for the exact inverse transport.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open First.Quartic.LabelScheme
open scoped Kronecker

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem uniform :
    Word Γ (fun a => ((q a).block (i a)).vector (fun _ => 1)) := by
  apply (h.coordinates i hi (h.axis i hi)).pack (fun _ _ => 1)
  intro β Δ e r x hx
  exact (h.atLabel i hi).arithmetic.one.pull e r.port r.value

theorem scaleBlock (w : ∀ a, (q a).P.Block (i a))
    (hw : Word Γ (fun a => ((q a).block (i a)).vector (w a)))
    (c : ∀ a, (q a).P.K (i a)) (hc : Word Γ (fun a => ((q a).field (i a)).scalar (c a))) :
    Word Γ (fun a => ((q a).block (i a)).vector (c a • w a)) := by
  have b := h.coordinates i hi (h.axis i hi)
  apply b.pack (fun a => c a • w a)
  intro β Δ e r x hx
  have z := (b.pull e r.port r.value).get (fun a => w (e a)) (hw.pull e r.port r.value) x hx
  exact ((h.atLabel i hi).arithmetic.weaken r).mul _ _ (hc.pull e r.port r.value) z

variable (j : ∀ a, (q a).I) (hj : Num Γ (fun a => (q a).rank (j a)))
    (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (u : ∀ a, (q a).P.ρ.act (i a) (g a) = j a)
include hj hg

theorem travelEntry
    (w : ∀ a, (q a).P.Block (i a)) (hw : Word Γ (fun a => ((q a).block (i a)).vector (w a)))
    (x : ∀ a, (q a).P.Axes (i a)) (y : ∀ a, (q a).P.Axes (j a))
    (hx : Num Γ (fun a => (((q a).axis (i a)).number (x a)).val))
    (hy : Num Γ (fun a => (((q a).axis (j a)).number (y a)).val)) :
    Word Γ (fun a => ((q a).field (j a)).scalar
      ((q a).P.σ (u a) (w a (x a)) *
        (((q a).P.standard (i a) (j a) ⊗ₖ (q a).P.δ (u a)) (x a) (y a)))) := by
  have s := h.secondAxis i hi
  have t := h.secondAxis j hj
  have c := t.field
  have x₁ := s.first (a := fun a => (q a).firstAxis (i a)) x hx
  have x₂ := s.second (a := fun a => (q a).firstAxis (i a)) x hx
  have y₁ := t.first (a := fun a => (q a).firstAxis (j a)) y hy
  have y₂ := t.second (a := fun a => (q a).firstAxis (j a)) y hy
  have z := (h.coordinates i hi (h.axis i hi)).get w hw x hx
  have r : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have σ := h.change r i j hi hj g hg u (fun a => w a (x a)) z
  have δ := h.entry r i j hi hj g hg u (fun a => (x a).2) (fun a => (y a).2) x₂ y₂
  have m := Entry.select (K := fun a => (q a).field (j a)) _ (bit_eq_num x₁ y₁)
    (fun _ => 1) (fun _ => 0) c.one c.zero
  exact c.mul _ _ σ (c.mul _ _ m δ)

theorem forward
    (w : ∀ a, (q a).P.Block (i a)) (hw : Word Γ (fun a => ((q a).block (i a)).vector (w a))) :
    Word Γ (fun a => ((q a).block (j a)).vector ((q a).P.basic (u a) (w a))) := by
  apply (h.coordinates j hj (h.axis j hj)).pack (fun a => (q a).P.basic (u a) (w a))
  intro β Δ e r y hy
  have p := h.pull e r.port r.value
  have a := hi.pull e r.port r.value
  have b := hj.pull e r.port r.value
  have d : Axes.Visible Δ (fun z => (q (e z)).field (j (e z)))
      (fun z => (q (e z)).axis (i (e z))) :=
    ⟨(p.atLabel _ b).arithmetic,(p.axis _ a).size⟩
  let v := fun z x => (q (e z)).P.σ (u (e z)) (w (e z) x) *
    (((q (e z)).P.standard (i (e z)) (j (e z)) ⊗ₖ (q (e z)).P.δ (u (e z))) x (y z))
  apply d.sumScalars v
  intro γ Θ f t x hx
  have m := p.pull f t.port t.value
  exact m.travelEntry _ (a.pull f t.port t.value) _ (b.pull f t.port t.value) _
    (Word.pull (Word.pull hg e r.port r.value) f t.port t.value)
    (fun z => u (e (f z))) (fun z => w (e (f z)))
    ((hw.pull e r.port r.value).pull f t.port t.value) x _
    hx (hy.pull f t.port t.value)

theorem backward
    (w : ∀ a, (q a).P.Block (j a)) (hw : Word Γ (fun a => ((q a).block (j a)).vector (w a))) :
    Word Γ (fun a => ((q a).block (i a)).vector
      (((q a).P.travel (u a)).symm (w a))) := by
  let a := fun z => (q z).P.back (u z)
  let k := fun z => (g z)⁻¹
  have hk : Scan.Table Γ (fun z => (q z).v.act (k z)) :=
    Word.congr (hg.inv h.degree) fun _ => by simp only [k,map_inv]
  choose c hc using fun z => (q z).P.returns (u z)
  let v := fun z => (q z).P.basic (u z) (fun _ => 1)
  let t := fun z => (q z).P.basic (a z) (v z)
  have ht := h.forward j hj i hi k hk a v (h.forward i hi j hj g hg u _ (h.uniform i hi))
  let x := fun z => ((⟨0,(q z).P.hp (i z)⟩ : Fin ((q z).P.p (i z))),
    (⟨0,(q z).P.hd (i z)⟩ : Fin ((q z).P.d (i z))))
  have hx := (h.secondAxis i hi).pair (a := fun z => (q z).firstAxis (i z))
    (fun z => (x z).1) (fun z => (x z).2) (Num.const _ 0) (Num.const _ 0)
  have b := (h.coordinates i hi (h.axis i hi)).get t ht x hx
  have r : Word Γ (fun z => ((q z).field (i z)).scalar (c z).val) := by
    apply b.congr
    intro z
    have eq := congrFun (hc z (fun _ => 1)) (x z)
    rw [Pi.smul_apply,smul_eq_mul,mul_one] at eq
    exact congrArg ((q z).field (i z)).scalar eq
  have s := Entry.reciprocal (K := fun z => (q z).field (i z))
    (h.atLabel i hi).arithmetic (fun z => (c z).val) (fun z => (c z).ne_zero) r
  apply (h.scaleBlock i hi (fun z => (q z).P.basic (a z) (w z))
    (h.forward j hj i hi k hk a w hw) (fun z => (c z).val⁻¹) s).congr
  intro z
  apply congrArg ((q z).block (i z)).vector
  obtain ⟨y,hy⟩ := ((q z).P.travel (u z)).surjective (w z)
  rw [← hy,LinearEquiv.symm_apply_apply]
  change (c z).val⁻¹ • (q z).P.basic ((q z).P.back (u z)) ((q z).P.basic (u z) y) = y
  rw [hc,smul_smul,inv_mul_cancel₀ (c z).ne_zero,one_smul]

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
