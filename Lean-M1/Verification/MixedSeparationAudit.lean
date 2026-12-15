import GITheory.Position.Budget.Separation

/-!
# The separation test with one full lock and a cubic outer budget

The test uses ordinary sums of translated coefficient spaces, allows
overlapping positions and uses the ambient size in the numerical bound.
-/

noncomputable section

namespace GI.Verification.MixedSeparationAudit

open GI.Position

universe v
variable {G X : Type v} [Group G] [Finite G] [Fintype X] [DecidableEq X]
  (P : Subgroup (Wreath G X))
  {F R : Type*} [Field F] [Ring R] [Finite R] [Algebra F R]
  (A : Subalgebra F R) (s : P → Rˣ)

def sum (I U J : Finset X) : Submodule F R :=
  ⨆ g : P, ⨆ _ : (∀ x ∈ I ∪ U, g.val.outer x = x ∧ g.val.base x = 1) ∧
    (∀ x ∈ J, g.val.outer x = x), A.toSubmodule.map (LinearMap.mulLeft F (s g : R))

variable (K : Subgroup P) [Group.IsPerfect K] (I : Finset X) {d : ℕ}

theorem separate (hd : Fintype.card X ≤ d)
    (hk : ∀ k ∈ K, ∀ i ∉ I, k.val.outer i = i ∧ k.val.base i = 1)
    (ho : (s 1 : R) = 1)
    (hn : ∀ g, (fun a : R => (↑(s g)⁻¹ : R)*a*(s g : R)) '' (A : Set R) = A)
    (hm : ∀ g h, (s g : R) * (s h : R) ∈ Set.range fun u : Aˣ =>
      (s (g*h) : R) * ((u : A) : R))
    (ht : ∀ U J : Finset X, U.card ≤ 1 →
      J.card ≤ 12 * (2^194 + 4096) * (1 + Nat.log 2 d)^3 + 1 →
      (fun k => (s k : R)) '' (K : Set P) ⊆ (sum P A s I U J : Set R)) :
    (fun k => (s k : R)) '' (K : Set P) ⊆ Set.range fun u : Aˣ => ((u : A) : R) := by
  have hs : (WreathAction.slots P.subtype).support K ⊆ I := by
    intro i hi
    obtain ⟨k,hk',he⟩ := (WreathAction.support_iff P.subtype).mp hi
    by_contra h
    exact he.elim (fun ne => ne (hk k hk' i h).1) (fun ne => ne (hk k hk' i h).2)
  have hprod (g h : P) : ∃ u : Aˣ, (s g : R) * (s h : R) =
      (s (g*h) : R) * ((u : A) : R) := by
    obtain ⟨u,hu⟩ := hm g h
    exact ⟨u,hu.symm⟩
  rintro _ ⟨k,hk',rfl⟩
  suffices ∃ u : Aˣ, (s k : R) = ((u : A) : R) by
    obtain ⟨u,hu⟩ := this
    exact ⟨u,hu.symm⟩
  refine BudgetTest.algebraic_separation P.subtype P.subtype_injective K I hs A s
    (Units.ext ho) (fun g a ha => (hn g).le (Set.mem_image_of_mem _ ha))
    hprod ?_ k hk'
  intro U J hu hj l hl
  unfold Splitting.budget Primitive.height Splitting.coefficient at hj
  rw [Nat.card_eq_fintype_card,Nat.add_comm (Nat.log 2 _)] at hj
  have hc := hj.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.log_mono_right hd) _) 3)) _)
  refine (show sum P A s I U J ≤ _ from ?_) (ht U J hu hc (Set.mem_image_of_mem _ hl))
  refine iSup₂_le fun g hg x hx => ?_
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
  refine Submodule.subset_span ⟨g,?_,a,ha,rfl⟩
  rw [BudgetTest.test,Subgroup.mem_inf,WreathAction.lock_iff,BudgetTest.mem_dual]
  exact ⟨fun i hi => hg.1 i (Finset.mem_union_left _ hi),
    fun i hi => hg.1 i (Finset.mem_union_right _ hi),hg.2⟩

#print axioms separate
#print axioms GI.Position.BudgetTest.orbits
#print axioms GI.Position.BudgetTest.slot_points
#print axioms GI.Splitting.small_base

end GI.Verification.MixedSeparationAudit
