import Isomorphism.SingleExponential.Auxiliary.Central.Admissible
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

/-!
# Dynamic programming for connected cuts

The stored table has one bit per mask and the loop takes one pass per
letter. Looking up the previous result uses a single address subtraction.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.QuarticProjection
open GI.Auxiliary.SingleExponential Central GI.Position.Batches
open First.Quartic.LabelScheme First.Quartic.Terminal
open scoped Classical

open First.Quartic.Inflation.Affine.Mixed

namespace CutData.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {d : α → CutData}
    (h : Visible Γ d)
include h

theorem readMask (j : ∀ i, (d i).Addr) (hj : Num Γ (fun i => (j i).val)) :
    SetWord Γ (fun i => mask (j i)) := by
  let n := fun i => (d i).n
  have hr := hj.congr fun i => congrArg Fin.val (mask_rank (j i)).symm
  apply SetWord.make h.degree
  have v := memberWord (Γ := Γ.bindFin n) (m := fun z => n z.1)
    (Y := fun z => mask (j z.1)) (i := Sigma.snd) (h.degree.liftFin n)
    (h.budget.liftFin n) (hr.liftFin n) (Num.finIndex Γ n)
  apply (v.iteTop (Num.const _ 1).ones (Num.const _ 0).ones).congr
  intro z
  by_cases hz : z.2 ∈ mask (j z.1) <;> simp [hz,bit]

theorem erase (A : ∀ i, (d i).Mask) (ha : SetWord Γ A)
    (hr : Num Γ (fun i => (address (A i)).val))
    (x : ∀ i, Fin (d i).n) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (address ((A i).erase (x i))).val) := by
  have b := bitPlace h.degree h.budget (i := x) hx
  apply ((ha.mem x hx).iteEq (Num.const _ 1) (hr.sub b) hr).congr
  intro i
  by_cases e : x i ∈ A i
  · rw [ite_eq_left (bit_true e),← previous e,Finset.sdiff_singleton_eq_erase]
  rw [ite_eq_right (mt (bit_eq _).mp e),Finset.erase_eq_of_notMem e]

theorem pass (t : α → ℕ)
    (ht : SetWord Γ (fun i => (d i).marked (t i)))
    (j : ∀ i, (d i).Addr) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (j i ∈ (d i).marked (t i + 1))) := by
  let n := fun i => (d i).n
  let a := fun i => mask (j i)
  have ha := h.readMask j hj
  have hr := hj.congr fun i => congrArg Fin.val (mask_rank (j i)).symm
  have hm := (ha.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  have u := (h.liftFin n).erase (fun z => a z.1) (ha.liftFin n)
    (hr.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have b := (ht.liftFin n).mem (fun z => address ((a z.1).erase z.2)) u
  have e := bit_exists (q := fun i x => x ∈ a i ∧ address ((a i).erase x) ∈
    (d i).marked (t i)) h.degree (bit_and hm b)
  have ok := bit_and (h.admissible ha) e
  apply (bit_not (bit_and (bit_not (bit_isZero hr)) (bit_not ok))).congr
  intro i
  rw [zero_address,← not_or,not_not]
  apply congrArg bit
  apply propext
  change _ ↔ j i ∈ Finset.univ.filter (fun u => (d i).live (t i+1) (mask u))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,a,(d i).test,(d i).next]

theorem table : SetWord Γ (fun i => (d i).marked (d i).n) := by
  let v := fun i t => Listed.mask ((d i).marked t)
  let m := fun i => 2 ^ (d i).n
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin fun z => v z.1 z.2
  have start : Word Γ (fun i => v i 0) := by
    apply Listed.Spread.encode h.budget
    apply SetWord.make h.budget
    apply (bit_isZero (Num.finIndex Γ m)).congr
    intro z
    rw [marked,Finset.mem_filter,(d z.1).initial,← zero_address,mask_rank]
    simp
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    have a := h.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have b := Listed.Spread.decode (Γ := Δ) (q := fun z => m z.1)
      (I := fun z => (d z.1).marked z.2) (Word.input Δ none)
    let s := fun z : α × ℕ => m z.1
    apply Listed.Spread.encode a.budget
    apply SetWord.make a.budget
    exact (a.liftFin s).pass (fun z => z.1.2) (b.liftFin s) Sigma.snd (Num.finIndex Δ s)
  apply Listed.Spread.decode
  exact Word.iterate (v := v) start h.degree step h.budget
    (fun _ _ _ => (List.length_ofFn).le)

theorem cuts : Archive.Visible Γ (fun _ => Listed.mask) (fun i => (d i).cuts) := by
  let n := fun i => (d i).ids.length
  have t := h.table
  have v := (h.liftFin n).readMask (fun z => (d z.1).ids.get z.2)
    ((t.liftFin n).get Sigma.snd (Num.finIndex Γ n))
  exact Archive.map (fun i => (d i).ids) (fun _ => mask) t.length
    (Listed.Spread.encode (h.degree.liftFin n) v)

end CutData.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
