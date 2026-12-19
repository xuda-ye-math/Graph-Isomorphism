import Isomorphism.SingleExponential.Auxiliary.Central.Numbering
import GITheory.Auxiliary.SingleExponential.Central.Edges

/-!
# Recovering an edge permutation

At adjacent cuts the two prescriptions leave a single missing image.
Try one letter there and check surjectivity and subgroup membership.
Uniqueness of the edge singles out the successful image.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.QuarticProjection
open GI.Auxiliary.SingleExponential Central GI.Position.Batches
open First.Quartic.LabelScheme First.Quartic.Terminal
open scoped Classical

namespace CutData

abbrev added (d : CutData) (i j : d.Slot) :=
  ∃ x ∉ d.atlas.part i, d.atlas.part j = insert x (d.atlas.part i)

def trial (d : CutData) (i j : d.Slot) (b x : Fin d.n) :=
  if x ∈ d.atlas.part i then x else
    if x ∈ d.atlas.part j then b else (d.atlas.r i * (d.atlas.r j)⁻¹).val x

abbrev valid (d : CutData) (i j : d.Slot) (b : Fin d.n) :=
  ∃ w : d.K, ⇑w.val = d.trial i j b

variable {d : CutData} {i j : d.Slot} {b x : Fin d.n} {w : d.K}

theorem match_trial (e : d.atlas.Edge i j w) (he : d.atlas.part j = insert x (d.atlas.part i)) :
    ⇑w.val = d.trial i j (w.val x) := by
  funext y
  by_cases hy : y ∈ d.atlas.part i
  · rw [trial,ite_eq_left hy,e.fixed _ hy]
  rw [trial,ite_eq_right hy]
  by_cases hj : y ∈ d.atlas.part j
  · have h : y = x := (Finset.mem_insert.mp (he ▸ hj)).resolve_right hy
    rw [ite_eq_left hj,h]
  rw [ite_eq_right hj,e.agrees _ hj]

theorem edge_of_trial (a : d.added i j) (h : ⇑w.val = d.trial i j b) : d.atlas.Edge i j w := by
  refine ⟨a,?_,?_⟩
  · intro y hy
    rw [congrFun h,trial,ite_eq_left hy]
  intro y hy
  obtain ⟨x,_,he⟩ := a
  have hi : y ∉ d.atlas.part i := fun ht => hy (he.symm ▸ Finset.mem_insert_of_mem ht)
  rw [congrFun h,trial,ite_eq_right hi,ite_eq_right hy]

theorem edge_iff : (∃ w, d.atlas.Edge i j w) ↔ d.added i j ∧ ∃ b, d.valid i j b := by
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨x,_,he⟩ := e.adjacent
    exact ⟨e.adjacent,_,w,match_trial e he⟩
  rintro ⟨a,b,w,h⟩
  exact ⟨w,edge_of_trial a h⟩

theorem valid_iff (e : d.atlas.Edge i j w) (hx : x ∉ d.atlas.part i)
    (he : d.atlas.part j = insert x (d.atlas.part i)) : d.valid i j b ↔ b = w.val x := by
  constructor
  · rintro ⟨v,hv⟩
    have ev := e.unique (edge_of_trial e.adjacent hv)
    have hj : x ∈ d.atlas.part j := he.symm ▸ Finset.mem_insert_self _ _
    rw [ev,congrFun hv,trial,ite_eq_right hx,ite_eq_left hj]
  rintro rfl
  exact ⟨w,match_trial e he⟩

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {s : α → CutData} (h : Visible Γ s)
include h

theorem insertMask (A : ∀ a, (s a).Mask) (ha : SetWord Γ A)
    (y : ∀ a, Fin (s a).n) (hy : Num Γ (fun a => (y a).val)) :
    SetWord Γ (fun a => insert (y a) (A a)) := by
  let n := fun a => (s a).n
  have j := Num.finIndex Γ n
  have b := (ha.liftFin n).mem Sigma.snd j
  apply SetWord.make h.degree
  apply (bit_not (bit_and (bit_not (bit_eq_num j (hy.liftFin n))) (bit_not b))).congr
  intro z
  rw [← not_or,not_not,Fin.val_inj,Finset.mem_insert]

variable (i j : ∀ a, (s a).Slot) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))
include hi hj

theorem adjacent : Num Γ (fun a => bit ((s a).added (i a) (j a))) := by
  let n := fun a => (s a).n
  have r := h.liftFin n
  have x := Num.finIndex Γ n
  have a := (h.read i hi).1.liftFin n
  have b := (h.read j hj).1.liftFin n
  have e := r.equal b (r.insertMask _ a Sigma.snd x)
  exact bit_exists (q := fun u z => z ∉ (s u).atlas.part (i u) ∧
    (s u).atlas.part (j u) = insert z ((s u).atlas.part (i u))) h.degree
    (bit_and (bit_not (a.mem Sigma.snd x)) e)

theorem image (b : ∀ a, Fin (s a).n) (hb : Num Γ (fun a => (b a).val))
    (x : ∀ a, Fin (s a).n) (hx : Num Γ (fun a => (x a).val)) :
    Num Γ (fun a => ((s a).trial (i a) (j a) (b a) (x a)).val) := by
  obtain ⟨a,u⟩ := h.read i hi
  obtain ⟨c,v⟩ := h.read j hj
  have t := (u.mul (v.inv h.degree) h.degree).apply (j := x) hx
  apply ((a.mem x hx).iteEq (Num.const _ 1) hx
    ((c.mem x hx).iteEq (Num.const _ 1) hb t)).congr
  intro z
  simp only [bit_eq,trial,Subgroup.coe_mul,Subgroup.coe_inv]
  split_ifs <;> rfl

theorem trialTest (b : ∀ a, Fin (s a).n) (hb : Num Γ (fun a => (b a).val)) :
    Num Γ (fun a => bit ((s a).valid (i a) (j a) (b a))) := by
  let n := fun a => (s a).n
  let m := fun z : Σ a, Fin (n a) => n z.1
  let f := fun a => (s a).trial (i a) (j a) (b a)
  have val := (h.liftFin n).image (fun z => i z.1) (fun z => j z.1) (hi.liftFin n)
    (hj.liftFin n) (fun z => b z.1) (hb.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have all : Num Γ (fun a => bit (Function.Surjective (f a))) := by
    apply bit_forall (q := fun a y => ∃ x, f a x = y) h.degree
    apply bit_exists (q := fun z x => f z.1 x = z.2) (h.degree.liftFin n)
    have t := ((h.liftFin n).liftFin m).image (fun z => i z.1.1) (fun z => j z.1.1)
      ((hi.liftFin n).liftFin m) ((hj.liftFin n).liftFin m) (fun z => b z.1.1)
      ((hb.liftFin n).liftFin m) Sigma.snd (Num.finIndex _ m)
    exact (bit_eq_num t ((Num.finIndex Γ n).liftFin m)).congr fun _ => by rw [Fin.val_inj]
  let P := fun a => Function.Surjective (f a)
  apply cases_word (P := P) all
  · let e := @Subtype.val α P
    let u := fun a : Subtype P =>
      Equiv.ofBijective (f a.val) ⟨Finite.injective_iff_surjective.mpr a.property,a.property⟩
    have w : Scan.Table (Γ.reindex e) u := by
      apply Scan.table (h.degree.reindex e)
      apply val.pull (Δ := (Γ.reindex e).bindFin (n ∘ e)) (fun z => ⟨e z.1,z.2⟩) id
      rintro (_|_) _ <;> rfl
    apply ((h.reindex e).member u w).congr
    intro a
    apply congrArg bit
    refine propext ⟨fun z => ⟨⟨u a,z⟩,rfl⟩,?_⟩
    rintro ⟨k,hk⟩
    exact (show k.val = u a from Equiv.ext (congrFun hk)) ▸ k.property
  apply (Num.const _ 0).congr
  intro a
  apply (bit_false _).symm
  rintro ⟨k,hk⟩
  apply a.property
  unfold P f
  rw [← hk]
  exact k.val.surjective


theorem possible : Num Γ (fun a => bit (∃ w, (s a).atlas.Edge (i a) (j a) w)) := by
  let n := fun a => (s a).n
  have t := (h.liftFin n).trialTest (fun z => i z.1) (fun z => j z.1) (hi.liftFin n)
    (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have b := bit_exists (q := fun a => (s a).valid (i a) (j a)) h.degree t
  exact (bit_and (h.adjacent i j hi hj) b).congr fun _ => congrArg bit (propext edge_iff.symm)

theorem edge (w : ∀ a, (s a).K) (hw : ∀ a, (s a).atlas.Edge (i a) (j a) (w a)) :
    Scan.Table Γ (fun a => (w a).val) := by
  let n := fun a => (s a).n
  have t := (h.liftFin n).trialTest (fun z => i z.1) (fun z => j z.1) (hi.liftFin n)
    (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
  choose x hx he using fun a => (hw a).adjacent
  let b := fun a => (w a).val (x a)
  have hb := GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.degree b
    (t.congr fun z => congrArg bit (propext (valid_iff (hw z.1) (hx z.1) (he z.1))))
  apply Scan.table h.degree
  apply ((h.liftFin n).image (fun z => i z.1) (fun z => j z.1) (hi.liftFin n)
    (hj.liftFin n) (fun z => b z.1) (hb.liftFin n) Sigma.snd (Num.finIndex Γ n)).congr
  exact fun z => congrArg Fin.val (congrFun (match_trial (hw z.1) (he z.1)) z.2).symm

end Visible

end CutData
end GI.RAM.Auxiliary.SingleExponential.Lifts
