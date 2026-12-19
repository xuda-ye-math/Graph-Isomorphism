import GIMachine.Auxiliary.SingleExponential.Central.Select
import Isomorphism.SingleExponential.Auxiliary.Central.Offsets
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

/-!
# Physical numbering in a filtered list
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open First.Quartic.Inflation.Affine.Mixed First.Quartic.LabelScheme
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

namespace Axes

variable {α β : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I : α → Type} {a : ∀ i, Axes (I i)}
    {p : ∀ i, I i → Prop} [∀ i, DecidablePred (p i)]

def Selection (Γ : Formula.Context α)
    (a : ∀ i, Axes (I i)) (p : ∀ i, I i → Prop) [∀ i, DecidablePred (p i)] :=
  Archive.Visible Γ (fun _ j => ones j.val) (fun i => (a i).retained (p i))

namespace Selection

theorem make (h : Visible Γ K a)
    (hp : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x : ∀ z, I (e z), Num Δ (fun z => ((a (e z)).number (x z)).val) →
      Num Δ (fun z => bit (p (e z) (x z)))) :
    Selection Γ a p := by
  let l := fun i => List.finRange (a i).size
  let n := fun i => (l i).length
  let u := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have v : Num (Γ.bindFin n) (fun z => (u z).val) :=
    (Num.finIndex Γ n).congr fun _ => by simp [u,l]
  have t := Archive.visible (l := l) (f := fun i (j : Fin (a i).size) => ones j.val)
    (h.size.congr fun _ => List.length_finRange.symm) v
  apply t.filter (fun i j => decide (p i ((a i).atIndex j)))
  have q := hp (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
    (fun z => (a z.1).atIndex (u z))
    (v.congr fun z => congrArg Fin.val ((a z.1).number.apply_symm_apply (u z)).symm)
  exact q.congr fun _ => by rw [decide_eq_true_eq]

variable (h : Selection Γ a p)
include h

theorem axes (g : Visible Γ K a) :
    Visible Γ K (fun i => (a i).select (p i)) := ⟨g.field,Archive.Visible.count h⟩

theorem original (j : ∀ i, {x // p i x})
    (hj : Num Γ (fun i => (((a i).select (p i)).number (j i)).val)) :
    Num Γ (fun i => ((a i).number (j i).val).val) := by
  apply Num.congr (Archive.Visible.get h (fun i => ((a i).select (p i)).number (j i)) hj)
  exact fun i => congrArg Fin.val ((a i).select_at _ _)

theorem rank (j : ∀ i, {x // p i x})
    (hj : Num Γ (fun i => ((a i).number (j i).val).val)) :
    Num Γ (fun i => (((a i).select (p i)).number (j i)).val) := by
  let n := fun i => ((a i).retained (p i)).length
  have t : Num (Γ.bindFin n) (fun z => (((a z.1).retained (p z.1)).get z.2).val) :=
    Archive.Visible.entries h
  apply locate (Archive.Visible.count h)
  apply (bit_eq_num t (hj.liftFin n)).congr
  intro z
  have nd : ((a z.1).retained (p z.1)).Nodup := (List.nodup_finRange (a z.1).size).filter
    (fun k => decide (p z.1 ((a z.1).atIndex k)))
  rw [Fin.val_inj,← (a z.1).select_at (p z.1) (j z.1),
    (List.nodup_iff_injective_get.mp nd).eq_iff]

end Selection
end Axes
end GI.RAM.Auxiliary.SingleExponential.Lifts
