import Isomorphism.SingleExponential.Auxiliary.Central.Reachable
import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
import GIMachine.Quartic.Aligned.Common.Fields

/-!
# Numbering cosets across the reachable cuts

Each record contains the cut bitmap and one permutation. Count and
index the concatenated list in the order of the retained bitmaps.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.QuarticProjection
open GI.Auxiliary.SingleExponential Central GI.Position.Batches
open First.Quartic.LabelScheme First.Quartic.Terminal
open scoped Classical

open First.Quartic.Inflation.Affine.Mixed GI.RAM.Quartic.Aligned.Common

namespace CutData

abbrev rows (d : CutData) := Cut.entries d.l d.cuts

abbrev Slot (d : CutData) := Fin d.rows.length

def record (d : CutData) (a : d.Mask × d.K) :=
  Driver.frame (Listed.mask a.1) ++ (Codec.permutation d.n).put a.2.val

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {d : α → CutData} (h : Visible Γ d)
include h

theorem rows : Archive.Visible Γ (fun i => (d i).record) (fun i => (d i).rows) := by
  let n := fun i => (d i).cuts.length
  let a := fun z : Σ i, Fin (n i) => (d z.1).cuts.get z.2
  let l := fun z => Cut.panel (d z.1).l (a z)
  let k := fun z => (l z).length
  let f := fun z : Σ i, Fin (n i) => ⇑(d z.1).K.subtype
  have v := h.liftFin n
  have c := h.cuts
  have m := c.entries
  have b := v.panel (Listed.Spread.decode (I := a) m)
    (fun z => (((d z.1).reachable (a z)).mp (List.get_mem _ _)).good)
  have hn := Atom.Probe.count (l := l) (f := f) b
  have hr := Atom.Probe.entries (l := l) (f := f) b v.degree
  apply Archive.flatMap (fun i => (d i).cuts)
    (fun i A => (Cut.panel (d i).l A).map (Prod.mk A)) c.count
  exact Archive.map l (fun z => Prod.mk (a z)) hn
    ((Fields.frame_word (m.liftFin k)).append hr)

theorem count : Num Γ (fun i => (d i).rows.length) := h.rows.count

theorem read (j : ∀ i, (d i).Slot) (hj : Num Γ (fun i => (j i).val)) :
    SetWord Γ (fun i => (d i).atlas.part (j i)) ∧
      Scan.Table Γ (fun i => ((d i).atlas.r (j i)).val) := by
  have r := h.rows.get j hj
  have b := Fields.split (w := fun i => Listed.mask ((d i).atlas.part (j i)))
    (tail := fun i => (Codec.permutation (d i).n).put ((d i).atlas.r (j i)).val) r
  exact ⟨Listed.Spread.decode b.1,b.2⟩

theorem equal {A B : ∀ i, (d i).Mask} (a : SetWord Γ A) (b : SetWord Γ B) :
    Num Γ (fun i => bit (A i = B i)) := by
  let n := fun i => (d i).n
  have ha := (a.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  have hb := (b.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  apply (bit_forall h.degree (q := fun i x => bit (x ∈ A i) = bit (x ∈ B i))
    (bit_eq_num ha hb)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [Finset.ext_iff]
  exact forall_congr' fun x => ⟨fun he => by rw [← bit_eq (_ ∈ _),he,bit_eq],fun he => by rw [he]⟩

theorem locate (A : ∀ i, (d i).Mask) (ha : SetWord Γ A)
    (hr : ∀ i, Cut.Reach (d i).K (A i)) (k : ∀ i, (d i).K)
    (hk : Scan.Table Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((d i).atlas.point (A i) (hr i) (k i)).val) := by
  let m := fun i => (d i).rows.length
  let v := h.liftFin m
  have u := ha.liftFin m
  obtain ⟨b,t⟩ := v.read Sigma.snd (Num.finIndex Γ m)
  have r := (hk.liftFin m).mul (t.inv v.degree) v.degree
  have g := v.sectionTest u (fun z => k z.1 * ((d z.1).atlas.r z.2)⁻¹) r
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.count
  apply (bit_and (v.equal b u) g).congr
  intro z
  exact congrArg bit (propext ((d z.1).atlas.point_iff.symm.trans eq_comm))

theorem shift (j : ∀ i, (d i).Slot) (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, (d i).K) (hk : Scan.Table Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((d i).atlas.shift.act (j i) (k i)).val) :=
  h.locate _ (h.read j hj).1 (fun i => (d i).atlas.reachable (j i))
    (fun i => (d i).atlas.r (j i) * k i) ((h.read j hj).2.mul hk h.degree)

theorem start : Num Γ (fun i => (d i).atlas.start.val) := by
  let m := fun i => (d i).rows.length
  have t := ((h.liftFin m).read Sigma.snd (Num.finIndex Γ m)).1
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.count
  apply (bit_isZero t.card).congr
  intro z
  rw [Finset.card_eq_zero]
  exact congrArg bit (propext ((d z.1).atlas.start_iff.symm.trans eq_comm))

theorem finish : Num Γ (fun i => (d i).atlas.finish.val) := by
  let m := fun i => (d i).rows.length
  have v := h.liftFin m
  have t := (v.read Sigma.snd (Num.finIndex Γ m)).1
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.count
  apply (v.equal t (SetWord.full v.degree)).congr
  exact fun z => congrArg bit (propext ((d z.1).atlas.finish_iff.symm.trans eq_comm))

end Visible

end CutData
end GI.RAM.Auxiliary.SingleExponential.Lifts
