import GITheory.Position.Algebra.Linear
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Independent check of algebraic separation

Take P to be an actual subgroup of the wreath product. Specify support,
trivial fixation, the sum of translated coefficient spaces, normalization
and unit cosets directly on the displayed coordinates. The allowed upper
bound on the number of slots can exceed their actual number.

Matrices use ordinary multiplication on row vectors. For abstract
endomorphisms the opposite algebra realizes the same right-action order.
Neither application assumes semisimplicity of the original coefficients.
-/

noncomputable section

namespace GI.Position.SeparationAudit

open Module

universe v

variable {G X : Type v} [Group G] (P : Subgroup (Wreath G X))
  {F R : Type*} [Field F] [Ring R] [Algebra F R] (A : Subalgebra F R) (s : P → Rˣ)

/-- Trivial fixation includes the local map and not just the position. -/
def fixed (g : P) (I : Finset X) : Prop :=
  ∀ i ∈ I, g.val.outer i = i ∧ g.val.base i = 1

def testSum (I : Finset X) : Submodule F R :=
  ⨆ g : P, ⨆ _ : fixed P g I, A.toSubmodule.map (LinearMap.mulLeft F (s g : R))

theorem testSum_eq (I : Finset X) :
    testSum P A s I = Submodule.span F
      {x | ∃ g ∈ (WreathAction.slots P.subtype).lock I, ∃ a ∈ A, x = (s g : R)*a} := by
  have hl (g : P) : g ∈ (WreathAction.slots P.subtype).lock I ↔ fixed P g I :=
    WreathAction.lock_iff _
  apply le_antisymm
  · refine iSup₂_le fun g hg x hx => ?_
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.subset_span ⟨g,(hl g).mpr hg,a,ha,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,a,ha,rfl⟩
    exact Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem ((hl g).mp hg)
      (Submodule.mem_map.mpr ⟨a,ha,rfl⟩))

variable [Fintype X] [DecidableEq X] (K : Subgroup P) (I : Finset X)

omit [DecidableEq X] in
theorem support_iff : (WreathAction.slots P.subtype).support K ⊆ I ↔
    ∀ k ∈ K, ∀ i ∉ I, k.val.outer i = i ∧ k.val.base i = 1 := by
  constructor
  · intro h k hk i hi
    by_contra hn
    exact hi (h ((WreathAction.support_iff P.subtype).mpr ⟨k,hk,not_and_or.mp hn⟩))
  · intro h i hi
    obtain ⟨k,hk,he⟩ := (WreathAction.support_iff P.subtype).mp hi
    by_contra hn
    obtain ⟨ho,hb⟩ := h k hk i hn
    exact he.elim (fun h' => h' ho) (fun h' => h' hb)

def Conditions (d : ℕ) : Prop :=
  (∀ k ∈ K, ∀ i ∉ I, k.val.outer i = i ∧ k.val.base i = 1) ∧
  (s 1 : R) = 1 ∧
  (∀ g, (fun a : R => (↑(s g)⁻¹ : R) * a * (s g : R)) '' (A : Set R) = (A : Set R)) ∧
  (∀ g h, (s g : R) * (s h : R) ∈ Set.range fun u : Aˣ => (s (g*h) : R) * ((u : A) : R)) ∧
  ∀ J : Finset X, J ⊆ Iᶜ → J.card ≤ 1 + ⌊Real.logb 2 (d : ℝ)⌋₊ →
    (fun k => (s k : R)) '' (K : Set P) ⊆ (testSum P A s (I ∪ J) : Set R)

def Conclusion : Prop :=
  (fun k => (s k : R)) '' (K : Set P) ⊆ Set.range fun u : Aˣ => ((u : A) : R)

variable [Finite G] [Group.IsPerfect K] {d : ℕ}

theorem of_pp [Finite R] (base : DoubleTest.{v,v}) (hd : Fintype.card X ≤ d)
    (hc : Conditions P A s K I d) : Conclusion P A s K := by
  obtain ⟨hk,ho,hn,hm,ht⟩ := hc
  have hnorm (g : P) (a : R) (ha : a ∈ A) : (↑(s g)⁻¹ : R)*a*(s g : R) ∈ A := by
    change _ ∈ (A : Set R)
    exact (hn g).le (Set.mem_image_of_mem _ ha)
  have hprod (g h : P) : ∃ u : Aˣ, (s g : R) * (s h : R) =
      (s (g*h) : R) * ((u : A) : R) := by
    obtain ⟨u,hu⟩ := hm g h
    exact ⟨u,hu.symm⟩
  rintro _ ⟨k,hk',rfl⟩
  suffices ∃ u : Aˣ, (s k : R) = ((u : A) : R) by
    obtain ⟨u,hu⟩ := this
    exact ⟨u,hu.symm⟩
  refine algebraic_separation base P.subtype P.subtype_injective K I
    ((support_iff P K I).mpr hk) A s (Units.ext ho) hnorm hprod ?_ k hk'
  intro J hJ hj k hk
  have hs : J ⊆ Iᶜ := fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp hJ.symm h)
  have he : J.card ≤ 1 + ⌊Real.logb 2 (d : ℝ)⌋₊ := by
    have hl := Real.natFloor_logb_natCast 2 d
    norm_num only [Nat.cast_ofNat] at hl
    rw [hl]
    rw [Nat.card_eq_fintype_card] at hj
    exact hj.trans (Nat.add_le_add_left (Nat.log_mono_right hd) _)
  rw [← testSum_eq]
  exact ht J hs he (Set.mem_image_of_mem _ hk)

theorem matrices [Finite F] {n : ℕ} (A : Subalgebra F (Matrix (Fin n) (Fin n) F))
    (s : P → (Matrix (Fin n) (Fin n) F)ˣ)
    (outer : Simple.OuterSolvable.{v}) (hd : Fintype.card X ≤ d)
    (hc : Conditions P A s K I d) : Conclusion P A s K :=
  of_pp P A s K I (doubleTest_of_outer outer) hd hc

theorem endomorphisms [Finite F] {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (A : Subalgebra F (End F U)ᵐᵒᵖ)
    (s : P → (End F U)ᵐᵒᵖˣ) (outer : Simple.OuterSolvable.{v}) (hd : Fintype.card X ≤ d)
    (hc : Conditions P A s K I d) : Conclusion P A s K := by
  let : Finite (End F U) := Module.finite_of_finite F
  let : Finite (End F U)ᵐᵒᵖ := Finite.of_injective _ MulOpposite.unop_injective
  exact of_pp P A s K I (doubleTest_of_outer outer) hd hc

#print axioms GI.Position.algebraic_separation
#print axioms GI.Position.doubleTest_of_outer
#print axioms matrices
#print axioms endomorphisms

end GI.Position.SeparationAudit
