import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Visible

/-!
# Bounding the actual enumeration and cut-index counters
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job)

abbrev I := x.a.Index
abbrev batch (j : x.I) := x.a.C.p.atRow j

theorem small (j : x.I) : (x.batch j).card ≤ x.B.t^2+x.B.t :=
  (x.N.local_size x.a.S.ht _ (x.a.C.p.atRow_mem j)).2.1

theorem limited (j : x.I) : (x.batch j).card ≤ 2^x.B.t :=
  (Finset.card_le_univ _).trans x.z.property

theorem cube (c : ℕ) : c * x.B.t ^ 3 ≤ (c * 4097) * (x.B.s + x.B.ℓ ^ 3) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (local_cube _ x.B.positive))

theorem cap (j : x.I) : Layout.cap (x.batch j).card x.B.t ≤
    2^((4*4097)*(x.B.s + x.B.ℓ ^ 3)) := by
  refine (cap_le (x.small j) (x.limited j)).trans (Nat.pow_le_pow_right (by decide)
    (le_trans ?_ (x.cube 4)))
  have he : x.B.t^2 ≤ x.B.t^3 := Nat.pow_le_pow_right x.a.S.ht (by decide)
  nlinarith only [he]

theorem cut (j : x.I) : 48^(x.batch j).card ≤ 2^((12*4097)*(x.B.s + x.B.ℓ ^ 3)) := by
  refine (Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) _).trans ?_
  rw [← Nat.pow_mul]
  refine Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ (x.small j)).trans (le_trans ?_ (x.cube 12)))
  have h : x.B.t ≤ x.B.t^2 := Nat.le_self_pow (by decide) _
  have he : x.B.t^2 ≤ x.B.t^3 := Nat.pow_le_pow_right x.a.S.ht (by decide)
  omega

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

abbrev Rates (Γ : Context α) (x : α → Job) :=
  Local.Prices Γ (fun i => (x i).B.s) (fun i => (x i).B.ℓ)

namespace Rates

variable (h : Rates Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Rates Δ (x ∘ e) :=
  ⟨h.slots.pull e k he,h.bound.pull e k he,fun c => (h.power c).pull e k he⟩

theorem liftFin (n : α → ℕ) : Rates (Γ.bindFin n) (x ∘ Sigma.fst) :=
  pull h Sigma.fst some (fun _ _ => rfl)

variable (j : ∀ i, (x i).I) (u : Shown Γ (fun i => board (x i).a)
    (fun i => (x i).batch (j i)))
include u

theorem cap : Num Γ (fun i => Layout.cap ((x i).batch (j i)).card (x i).B.t) := by
  have hn := Shown.card u
  have hb := h.power (4*4097)
  have hc := Local.Prices.cap h (fun i => (x i).B.positive)
  have hl := fun i => (x i).cap (j i)
  have hp := Principal.Grade.power hc hn hb (fun _ => Nat.pow_pos (by decide))
    (fun i => (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (hl i))
  have hf := (GI.RAM.First.Affine.Chart.Locate.Branch.factorial hb hn).congr
    (fun i => min_eq_right ((Nat.le_mul_of_pos_left _ (Nat.pow_pos
      (Nat.pow_pos (by decide)))).trans (hl i)))
  exact hp.mul hf

theorem cut : Num Γ (fun i => 48^((x i).batch (j i)).card) := by
  have b := Principal.Grade.power (Num.const Γ 48) (Shown.card u) (h.power (12*4097)) (fun _ => (by decide : 0 < (48 : ℕ)))
    (fun i => (x i).cut (j i))
  exact b

end Rates

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

