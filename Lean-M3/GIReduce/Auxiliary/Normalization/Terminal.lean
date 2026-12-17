import GIReduce.Auxiliary.Normalization.Solve

/-!
# Empty products and the full-coset check

A point test on the representative and on its translates by the
listed generators recognizes the whole coset. Only a proper
restriction on a nonempty product can require another procedure.
-/

namespace GI.Auxiliary.Normalization

open GI.FiniteAlgebra.Transport Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X}
  {s : ℕ} {T : Set G}

namespace Path

variable (x : Path π s) (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ T)

def complete := test x.z && x.gens.all fun g => test (g*x.z)

include ok in
theorem complete_iff (ht : TernaryClosed T) :
    x.complete test ↔ RightSet x.frame.K x.z ⊆ T := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,ok]
  constructor
  · rintro ⟨hz,hg⟩
    obtain ⟨H,he⟩ := ternary_is_rightSet ht hz
    have hl : x.frame.K ≤ H := by
      rw [← x.top,listGroup,Subgroup.closure_le]
      intro g hm
      have h := he ▸ hg g hm
      simpa [mem_rightSet] using h
    rw [he]
    exact fun _ h => hl h
  · intro h
    refine ⟨h (mem_rightSet_self _ _),fun g hg => h ?_⟩
    rw [mem_rightSet,mul_inv_cancel_right,← x.top]
    exact Subgroup.subset_closure hg

theorem singleton (he : x.frame.cells = []) :
    RightSet x.frame.K x.z = {x.z} := by
  ext g
  constructor
  · intro hg
    exact mul_inv_eq_one.mp (x.frame.faithful _ hg (by simp [he]))
  · rintro rfl
    exact mem_rightSet_self _ _

end Path

abbrev Remaining (π : G →* Perm X) (s : ℕ) (T : Set G) :=
  ∀ x : Path π s, x.frame.Normal → x.frame.cells ≠ [] →
    ¬ RightSet x.frame.K x.z ⊆ T → Restrict T x

def terminal (ht : TernaryClosed T) (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ T)
    (rem : Remaining π s T) : Procedure π s T := fun x h =>
  if e : x.complete test then .full ((x.complete_iff test ok ht).mp e)
  else
    have hn := mt (x.complete_iff test ok ht).mpr e
    if hz : x.frame.cells = [] then
      .empty (by
        rw [Path.target,x.singleton hz]
        rw [x.singleton hz,Set.singleton_subset_iff] at hn
        ext g
        simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
        rintro ⟨hg,rfl⟩
        exact hn hg)
    else rem x h hz hn

def below (h : width s < threshold s) : Remaining π s T := by
  intro x hn hi _
  apply False.elim
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ hi
  exact h.not_ge ((hn.ready c hc).1.trans (x.frame.valid c hc).cap)

end GI.Auxiliary.Normalization
