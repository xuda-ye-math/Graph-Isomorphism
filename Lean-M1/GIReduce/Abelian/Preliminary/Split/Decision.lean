import GIReduce.Abelian.Preliminary.Split.Center
import GITheory.Abelian.Preliminary.Aggregate.Transport

/-!
# Deciding the split branch on the actual block images

A single affirmative row suffices. The characteristic selection in
the containing groups and the transport of the pairs imply that every
other row then passes the same test.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful Subgroup

structure Batch {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} (C : Cover.Chart H Q I n) where
  row : I → Row C.top.ker
  ambient : List H
  generated : listGroup ambient = ⊤

namespace Batch

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} (B : Batch C)

def selected := C.rows.any fun i => (B.row i).selected C.kernel

variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    (h : C.Valid q π e)

def Valid (β : ∀ i, (B.row i).H →* J i) :=
  ∀ i, (B.row i).Valid C.kernel (R i) (h.entry i) (β i)

variable {B h} {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [DecidableEq I]
include a

theorem Valid.selected_iff : B.selected = true ↔
    ∃ i, ∃ E : Subgroup (J i), ∃ _ : E.Characteristic, Heavy.Accept E ∧ E ≤ R i := by
  rw [selected,List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,(a i).accepted hi C.kernel_generated (h.entry_onto i)⟩
  rintro ⟨i,E,_,ha,hle⟩
  exact ⟨i,C.complete i,(a i).selected ha C.kernel_generated (h.entry_onto i) hle⟩

theorem Valid.accepted (t : Aggregate.Pairs R) (hs : B.selected = true) :
    ∃ E : ∀ i, Subgroup (J i), ∃ _ : ∀ i, (E i).Characteristic,
      (∀ i, Heavy.Accept (E i)) ∧ (∀ i, E i ≤ R i) := by
  obtain ⟨i,F,_,hf,hle⟩ := a.selected_iff.mp hs
  obtain ⟨E,hE,ha⟩ := (uniform (t.equivalent R)).resolve_left
    (fun none => none i ⟨F,inferInstance,hf⟩)
  refine ⟨E,hE,ha,(t.containment R ha).resolve_right fun miss => miss i ?_⟩
  rwa [(ha i).unique hf]

end Batch
end GI.Abelian.Preliminary.Split
