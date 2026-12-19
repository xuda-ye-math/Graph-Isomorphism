import GIMachine.Auxiliary.SingleExponential.Central.CutData
import GIMachine.First.Affine.Chart.Seed.Stages
import GIMachine.First.Cap.Log

/-!
# Testing an independent cut by a capped traversal

A right ratio is in the subgroup precisely when it stabilizes the mask
and its restriction is a member of the displayed group. Failed traversals
discard their output as soon as the cap is exceeded.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.QuarticProjection
open GI.Auxiliary.SingleExponential Central GI.Position.Batches
open First.Quartic.LabelScheme First.Quartic.Terminal
open scoped Classical

open First.Affine.Chart

namespace CutData.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {d : α → CutData}
    (h : Visible Γ d)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => d (e i)) :=
  ⟨h.degree.pull e r he,h.budget.pull e r he,Word.pull h.generators e r he⟩

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => d z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun i => d (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem member (p : ∀ i, Perm (d i).n) (hp : Scan.Table Γ p) :
    Num Γ (fun i => bit (p i ∈ (d i).K)) :=
  (h.generators.member hp h.degree).congr fun i => by rw [(d i).generated]

theorem cap : Num Γ (fun i => Cut.bound (Fin (d i).n)) :=
  (Cap.fixed_power h.budget 484).congr fun _ => by rw [Cut.bound,Fintype.card_fin,← pow_mul,mul_comm]

variable {A : ∀ i, (d i).Mask} (ha : SetWord Γ A)
include ha

theorem stable (g : ∀ i, (d i).K) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => bit (Mixed.Stable (g i).val (A i))) := by
  let n := fun i => (d i).n
  have j := Num.finIndex Γ n
  have a := ha.liftFin n
  have left := a.mem (fun z => (g z.1).val z.2) ((hg.liftFin n).apply (j := Sigma.snd) j)
  apply bit_forall (q := fun i x => (g i).val x ∈ A i ↔ x ∈ A i) h.degree
  apply (bit_eq_num left (a.mem Sigma.snd j)).congr
  intro z
  apply congrArg bit
  exact propext ⟨fun he => by rw [← bit_eq (_ ∈ _),he,bit_eq],fun he => by rw [he]⟩

theorem restrict (g : ∀ i, (d i).K) (hg : Scan.Table Γ (fun i => (g i).val))
    (hs : ∀ i, Mixed.Stable (g i).val (A i)) :
    Scan.Table Γ (fun i => Mixed.mask (g i).val (A i) (hs i)) := by
  apply Scan.table h.degree
  let n := fun i => (d i).n
  have j := Num.finIndex Γ n
  have m := (ha.liftFin n).mem Sigma.snd j
  apply (m.iteEq (Num.const _ 1) ((hg.liftFin n).apply (j := Sigma.snd) j) j).congr
  intro z
  by_cases hz : z.2 ∈ A z.1
  · rw [ite_eq_left (bit_true hz),Mixed.mask_in _ hz]
  rw [ite_eq_right (mt (bit_eq _).mp hz),Mixed.mask_out _ hz]

theorem sectionTest (g : ∀ i, (d i).K) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => bit ((g i).val ∈ Cut.group (d i).K (A i))) := by
  let P := fun i => Mixed.Stable (g i).val (A i)
  apply cases_word (P := P) (h.stable ha g hg)
  · let e := @Subtype.val α P
    have a := h.reindex e
    have t := a.restrict (ha.reindex e) (fun i => g (e i)) (Word.reindex hg e)
      (fun i => i.property)
    apply (a.member _ t).congr
    intro i
    apply congrArg bit
    rw [Cut.mem,and_iff_right (g (e i)).property]
    exact propext ⟨fun hx => ⟨i.property,hx⟩,fun ⟨_,hx⟩ => hx⟩
  apply (Num.const _ 0).congr
  intro i
  exact (bit_false (fun he => i.property (Cut.mem.mp he).2.choose)).symm

theorem ratios : Seed.Matches Γ
    (fun i => cosets (Cut.sectionGroup (d i).K (A i))) (fun _ => QuotientGroup.mk 1)
    (fun i => (d i).K.subtype) := by
  intro β Δ e r he g k hg hk
  have a := h.pull e r he
  have t := hg.mul (hk.inv a.degree) a.degree
  apply (a.sectionTest (ha.pull e r he) (fun i => g i * (k i)⁻¹) t).congr
  exact fun i => congrArg bit (propext
    (cosets_iff (Cut.sectionGroup (d (e i)).K (A (e i))) (g i) (k i)).symm)

theorem admissible : Num Γ (fun i => bit (Cut.Good (d i).K (A i))) := by
  have r := Seed.limited_word (fun i => cosets (Cut.sectionGroup (d i).K (A i)))
    (fun _ => QuotientGroup.mk 1) (fun i => (d i).K.subtype) (fun i => (d i).l)
    h.degree h.cap h.cap h.generators (h.ratios ha)
  apply (bit_not (bit_isZero r.count)).congr
  intro i
  rw [List.length_map,← ne_eq,Seed.limited_ne]
  exact congrArg bit (propext (Cut.admissible _ (d i).top _))

theorem panel (ok : ∀ i, Cut.Good (d i).K (A i)) :
    PermList Γ (fun i => (Cut.panel (d i).l (A i)).map (d i).K.subtype) :=
  Seed.stages (fun i => cosets (Cut.sectionGroup (d i).K (A i)))
    (fun _ => QuotientGroup.mk 1) (fun i => (d i).K.subtype) (fun i => (d i).l)
    h.degree h.cap h.generators (fun i => Cut.fits _ _ (ok i)) (h.ratios ha)

end CutData.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
