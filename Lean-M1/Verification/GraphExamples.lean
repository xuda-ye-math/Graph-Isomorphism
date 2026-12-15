import GIReduce.Graph.RequestBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Regression cases for the flag reduction

These are kernel-checked mathematical tests, instantiated with exhaustive
stabilizers. The finite enumerations in the abstract plans are chosen
classically, so these examples do not claim an executable bit program.
-/

noncomputable section

namespace GI.Verification.GraphExamples

open GI.Graph SimpleGraph

theorem isolated_bound (n : ℕ) : DegreeBound (⊥ : SimpleGraph (Fin n)) 0 :=
  fun x => by simp

example : compareGraphs (enumerateSolver _) ⊥ ⊥ (isolated_bound 0) (isolated_bound 0) =
    some (Equiv.refl _) := rfl

example : ((graphPlan ⊥ ⊥ (isolated_bound 0) (isolated_bound 0)).requests
    (enumerateSolver _)).length = 0 := rfl

/-- An arbitrary number of isolated vertices requires matching repeated singletons. -/
theorem isolated_yes (n : ℕ) :
    ∃ σ, compareGraphs (enumerateSolver _) ⊥ ⊥ (isolated_bound n) (isolated_bound n) = some σ := by
  have h := flags_of_string (enumerateSolver _) ⊥ ⊥ (isolated_bound n) (isolated_bound n)
  cases e : compareGraphs (enumerateSolver _) ⊥ ⊥ (isolated_bound n) (isolated_bound n) with
  | none => rw [e] at h; exact (h ⟨Iso.refl⟩).elim
  | some σ => exact ⟨σ, rfl⟩

def twins : SimpleGraph (Fin 6) :=
  (cycleGraph 3 ⊕g cycleGraph 3).comap (finSumFinEquiv (m := 3) (n := 3)).symm

def twinIso : twins ≃g (cycleGraph 3 ⊕g cycleGraph 3) :=
  Iso.comap (finSumFinEquiv (m := 3) (n := 3)).symm _

theorem twin_color (x : Fin 6) : color twins x = 2 := by
  rw [← iso_color twinIso x]
  cases twinIso x with
  | inl i =>
    rw [color, neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      ncard_neighborSet]
    exact cycleGraph_degree_three_le (n := 0)
  | inr i =>
    rw [color, neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      ncard_neighborSet]
    exact cycleGraph_degree_three_le (n := 0)

theorem six_color (x : Fin 6) : color (cycleGraph 6) x = 2 := by
  rw [color, ncard_neighborSet]
  exact cycleGraph_degree_three_le (n := 3)

theorem twin_bound : DegreeBound twins 2 := fun x => (twin_color x).le
theorem six_bound : DegreeBound (cycleGraph 6) 2 := fun x => (six_color x).le

/-- Repeated nontrivial components survive an arbitrary relabeling. -/
theorem repeated_yes (e : Equiv.Perm (Fin 6)) :
    let H := twins.comap e
    let hH : DegreeBound H 2 := fun x =>
      ((iso_color (Iso.comap e twins) x).symm.trans (twin_color _)).le
    ∃ σ, compareGraphs (enumerateSolver _) twins H twin_bound hH = some σ ∧
      ∀ x y, twins.Adj x y ↔ H.Adj (σ x) (σ y) := by
  intro H hH
  have h := flags_of_string (enumerateSolver _) twins H twin_bound hH
  cases he : compareGraphs (enumerateSolver _) twins H twin_bound hH with
  | none =>
    rw [he] at h
    exact (h ⟨(Iso.comap e twins).symm⟩).elim
  | some σ =>
    rw [he] at h
    exact ⟨σ, rfl, h⟩

/-- Two triangles and a six-cycle have the same degree at every label. -/
theorem same_colors_reject :
    (∀ x, color twins x = color (cycleGraph 6) x) ∧
    compareGraphs (enumerateSolver _) twins (cycleGraph 6) twin_bound six_bound = none := by
  refine ⟨fun x => (twin_color x).trans (six_color x).symm, ?_⟩
  have h := flags_of_string (enumerateSolver _) twins (cycleGraph 6) twin_bound six_bound
  cases he : compareGraphs (enumerateSolver _) twins (cycleGraph 6) twin_bound six_bound with
  | none => rfl
  | some σ =>
    rw [he] at h
    have hc := (isoOfCorrect h).preconnected_iff.mpr preconnected_cycleGraph
    exact (not_preconnected_sum (twinIso.preconnected_iff.mp hc)).elim

/-- In a four-cycle, the opposite vertex has two distinct incoming flags.
The quotient must identify them without losing either incidence. -/
theorem shared_endpoint :
    ∃ f g : GI.Graph.Flag (cycleGraph 4) {0} 1, origin f ≠ origin g ∧
      endpoint f = endpoint g ∧ (endpoint f).val = 2 ∧
      Quotient.mk (EndpointRel _ _ _) f = Quotient.mk (EndpointRel _ _ _) g := by
  have h1 : (1 : Fin 4) ∈ explored (cycleGraph 4) {0} 1 :=
    Or.inr ⟨0, by simp, by decide⟩
  have h3 : (3 : Fin 4) ∈ explored (cycleGraph 4) {0} 1 :=
    Or.inr ⟨0, by simp, by decide⟩
  have h2 : (2 : Fin 4) ∈ frontier (cycleGraph 4) {0} 1 := by
    apply (mem_frontier_iff _ _ _ _).mpr
    refine ⟨?_, 1, h1, by decide⟩
    rw [mem_explored_succ, explored_zero]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    decide
  let f : GI.Graph.Flag (cycleGraph 4) {0} 1 := ⟨(⟨1, h1⟩, ⟨2, h2⟩), by change (cycleGraph 4).Adj 1 2; decide⟩
  let g : GI.Graph.Flag (cycleGraph 4) {0} 1 := ⟨(⟨3, h3⟩, ⟨2, h2⟩), by change (cycleGraph 4).Adj 3 2; decide⟩
  refine ⟨f, g, ?_, rfl, rfl, Quotient.sound (show endpoint f = endpoint g from rfl)⟩
  intro e
  have : (1 : Fin 4) = 3 := congrArg Subtype.val e
  contradiction

end GI.Verification.GraphExamples

#print axioms GI.Verification.GraphExamples.same_colors_reject
#print axioms GI.Verification.GraphExamples.repeated_yes
#print axioms GI.Verification.GraphExamples.shared_endpoint
#print axioms GI.Graph.graph_trace
#print axioms GI.Graph.Request.answerCode_eq
