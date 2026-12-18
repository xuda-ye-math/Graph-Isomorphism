import GITheory.FPT.Classification
import GITheory.FPT.Ledger
import GITheory.FPT.Outer
import GIReduce.Abelian.Preliminary.Split.Decision

/-!
# Paying for the computed split branch

Rejection includes failure of the test itself and failure of containment.
Acceptance reserves two full copies of the residual mass for a single
ordinary diagonal question. The equation budget uses the actual centers.
-/

namespace GI.Abelian.Preliminary.Split.Batch

open GI.Height

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} {B : Batch C}
variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    {h : C.Valid q π e}

variable {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [DecidableEq I] [Fintype I] [∀ i, (R i).Normal]
    (t : Aggregate.Pairs R) (main : GI.CFSG.Factors)
    {v : I → ℕ} (p : ∀ i, Admissible (J i) (v i))

include a t main p

theorem Valid.rejected (hs : B.selected = false) :
    Cheap (fun i => ↥(R i)) v := by
  rcases Aggregate.charges R main.outer_order GI.CFSG.Scale.outer_window p t with h | ⟨E,_,ha,hle,_⟩
  · exact h
  by_cases hn : Nonempty I
  · obtain ⟨i⟩ := hn
    exact False.elim (Bool.false_ne_true (hs.symm.trans
      (a.selected_iff.mpr ⟨i,E i,inferInstance,ha i,hle i⟩)))
  have : IsEmpty I := not_nonempty_iff.mp hn
  simp [Cheap,total]

omit [∀ i, (R i).Normal] in
theorem Valid.charges (hs : B.selected = true) :
    ∃ E : ∀ i, Subgroup (J i), ∃ _ : ∀ i, (E i).Characteristic,
      (∀ i, Heavy.Accept (E i)) ∧ (∀ i, E i ≤ R i) ∧
      Charges v (fun i => (E i).subgroupOf (R i)) := by
  obtain ⟨E,hE,ha,hle⟩ := a.accepted t hs
  refine ⟨E,hE,ha,hle,fun i => Aggregate.contained _ (ha i) (hle i),?_,?_⟩
  · have hx := (large_ledger main.outer_order p ha).1
    exact doubled GI.CFSG.Scale.outer_window
      ((Finset.sum_le_sum fun i _ => Aggregate.quotient_mass (E := E i) (R i)).trans
        ((Nat.le_add_right _ _).trans hx))
  exact Finset.sum_le_sum fun i _ => Aggregate.bits _ (p i) (hle i)

end GI.Abelian.Preliminary.Split.Batch
