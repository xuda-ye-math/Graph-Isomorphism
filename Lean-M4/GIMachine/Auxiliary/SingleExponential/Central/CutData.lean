import GIReduce.Auxiliary.SingleExponential.Central.Panel
import GIMachine.First.Quartic.Terminal.Digits
import GIMachine.First.Quartic.Projection.Listed.Spread.Masks

/-!
# The reachable cuts in binary order

A table indexed by all bitmaps records the reachable cuts of size at
most the round number. A new cut requires one successful deletion and a
successful index test. This excludes isolated cuts of small index.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.QuarticProjection
open GI.Auxiliary.SingleExponential Central GI.Position.Batches
open First.Quartic.LabelScheme First.Quartic.Terminal
open scoped Classical

structure CutData where
  n : ℕ
  K : Subgroup (Perm n)
  l : List K
  top : listGroup l = ⊤

namespace CutData

variable (d : CutData)

abbrev Mask := Finset (Fin d.n)
abbrev Addr := Fin (2^d.n)

theorem generated : listGroup (d.l.map d.K.subtype) = d.K := by
  rw [listGroup_map,d.top,Subgroup.map_top,Subgroup.range_subtype]

def live (t : ℕ) (A : d.Mask) := Cut.Reach d.K A ∧ A.card ≤ t

theorem initial (A : d.Mask) : d.live 0 A ↔ A = ∅ := by
  refine ⟨fun h => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2),?_⟩
  rintro rfl
  exact ⟨.empty,by simp⟩

theorem next (t : ℕ) (A : d.Mask) :
    d.live (t+1) A ↔ A = ∅ ∨ Cut.Good d.K A ∧ ∃ x ∈ A, d.live t (A.erase x) := by
  constructor
  · rintro ⟨h,hc⟩
    cases h with
    | empty => exact .inl rfl
    | @add B x prev hx ok =>
      rw [Finset.card_insert_of_notMem hx] at hc
      exact .inr ⟨ok,x,Finset.mem_insert_self _ _,by
        rw [Finset.erase_insert hx]
        exact ⟨prev,Nat.le_of_succ_le_succ hc⟩⟩
  rintro (rfl|⟨ok,x,hx,hr,hc⟩)
  · exact ⟨.empty,by simp⟩
  have he := Finset.insert_erase hx
  have hg : Cut.Good d.K (insert x (A.erase x)) := he.symm ▸ ok
  have hp := Cut.Reach.add hr (Finset.notMem_erase x A) hg
  rw [he] at hp
  exact ⟨hp,by rw [Finset.card_erase_add_one hx |>.symm]; exact Nat.succ_le_succ hc⟩

def marked (t : ℕ) : Finset d.Addr := Finset.univ.filter fun j => d.live t (mask j)

theorem test (t : ℕ) (A : d.Mask) : address A ∈ d.marked t ↔ d.live t A := by
  simp [marked,address_mask]

abbrev ids := (GI.Tables.Label.order _).inside (d.marked d.n)

def cuts := d.ids.map mask

theorem distinct : d.cuts.Nodup :=
  (GI.Tables.Subset.Domain.inside_nodup _ _).map
    (Function.LeftInverse.injective (mask_rank (m := d.n)))

theorem reachable (A : d.Mask) : A ∈ d.cuts ↔ Cut.Reach d.K A := by
  rw [cuts,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [ids,GI.Tables.Subset.Domain.mem_inside,marked,Finset.mem_filter] at hj
    exact hj.2.1
  intro ha
  refine ⟨address A,?_,address_mask A⟩
  rw [ids,GI.Tables.Subset.Domain.mem_inside,d.test]
  exact ⟨ha,(Finset.card_le_univ A).trans_eq (Fintype.card_fin _)⟩

abbrev atlas := Cut.atlas d.l d.top d.cuts d.distinct d.reachable

structure Visible {α : Type} (Γ : Formula.Context α) (d : α → CutData) : Prop where
  degree : Num Γ (fun i => (d i).n)
  budget : Num Γ (fun i => 2 ^ (d i).n)
  generators : PermList Γ (fun i => (d i).l.map (d i).K.subtype)

end CutData
end GI.RAM.Auxiliary.SingleExponential.Lifts
