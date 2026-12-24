import GIReduce.Graph.Quadratic

/-!
# Independent checks of the graph-to-strings reduction

The input to this audit is an ordinary list in the ambient group for each
string request. Its closure must consist of exactly the elements preserving
the string. The decision and witness conclusions are written with explicit
permutations and adjacency predicates. The count states the complete sum over ordered component pairs,
including pairs inside each input.

The mathematical reduction uses finite enumerations chosen by equivalence
with `Fin`. A list encoding, efficient enumeration, and the bit cost of local
operations are not consequences of the request count.
-/

noncomputable section

namespace GI.Verification.FlagsAudit

open GI.Graph SimpleGraph

variable {n d : ℕ}

/-- Adapt untyped ambient generating lists, without choosing new generators. -/
def fromLists (gen : ∀ q : Request d, List q.A)
    (span : ∀ (q : Request d) (g : q.A),
      g ∈ Subgroup.closure {x | x ∈ gen q} ↔
        ∀ i, q.string i = q.string (q.action.act i g)) : StringSolver d := by
  intro q
  let K := q.action.colorStabilizer q.string
  let lift : {g // g ∈ gen q} → K := fun g =>
    ⟨g.val, (span q g.val).mp (Subgroup.subset_closure g.property)⟩
  refine ⟨(gen q).attach.map lift, ?_⟩
  apply Subgroup.map_injective K.subtype_injective
  rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.subtype_range]
  have he : K.subtype '' {g | g ∈ (gen q).attach.map lift} = {g | g ∈ gen q} := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact a.property
    · intro hg
      let a : {g // g ∈ gen q} := ⟨g, hg⟩
      exact ⟨lift a, List.mem_map.mpr ⟨a, List.mem_attach _ _, rfl⟩, rfl⟩
  rw [he]
  exact Subgroup.ext (span q)

/-- Failure excludes every bijection. Every returned bijection preserves
both edges and nonedges in the direction of the two inputs. -/
theorem full_answer
    (gen : ∀ q : Request (max 5 d), List q.A)
    (span : ∀ (q : Request (max 5 d)) (g : q.A),
      g ∈ Subgroup.closure {x | x ∈ gen q} ↔
        ∀ i, q.string i = q.string (q.action.act i g))
    (G H : SimpleGraph (Fin n))
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (hH : ∀ i, (H.neighborSet i).ncard ≤ d) :
    let out := (graphPlan G H hG hH).run (fromLists gen span)
    (out = none ↔ ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) ∧
      ∀ σ, out = some σ → ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j) := by
  have h := GI.flags_of_string (fromLists gen span) G H hG hH
  unfold compareGraphs at h
  dsimp only
  cases e : (graphPlan G H hG hH).run (fromLists gen span) with
  | none =>
    rw [e] at h
    refine ⟨⟨fun _ hσ => ?_, fun _ => rfl⟩, by simp⟩
    obtain ⟨σ, hs⟩ := hσ
    exact h ⟨⟨σ, fun {_ _} => (hs _ _).symm⟩⟩
  | some σ =>
    rw [e] at h
    exact ⟨iff_of_false (by simp) (fun hn => hn ⟨σ, h⟩), fun τ he => Option.some.inj he ▸ h⟩

/-- The mathematical solver interface has an inhabitant without a service
hypothesis. Its exhaustive lists are used only as a logical consistency test. -/
example (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Correct G H ((graphPlan G H hG hH).run (enumerateSolver _)) :=
  GI.flags_of_string _ _ _ _ _

/-- All same-order comparisons count, irrespective of whether they succeed.
Unequal-size pairs contribute zero. -/
theorem graph_count (solver : StringSolver (max 5 d)) (G H : SimpleGraph (Fin n))
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (hH : ∀ i, (H.neighborSet i).ncard ≤ d) :
    let visits := ((graphPlan G H hG hH).requests solver).length
    let xs := elements (G.ConnectedComponent ⊕ H.ConnectedComponent)
    visits = (if n = 0 then 0 else (xs.map fun i => (xs.map fun j =>
      if Nat.card (carrier i) = Nat.card (carrier j)
      then 3 * Nat.card (carrier i) * Nat.card (carrier j) else 0).sum).sum) ∧
      visits ≤ 12 * n ^ 2 :=
  ⟨(graphPlan_counts solver G H hG hH).1, graphPlan_quadratic solver G H hG hH⟩

end GI.Verification.FlagsAudit

#print axioms GI.flags_of_string
#print axioms GI.Graph.layer_invariant
#print axioms GI.Graph.rootWitness_none_iff
#print axioms GI.Graph.fromTable_none_iff
#print axioms GI.Graph.enumerateSolver
#print axioms GI.Graph.graphPlan_count
#print axioms GI.Graph.graphPlan_quadratic
#print axioms GI.Verification.FlagsAudit.full_answer
#print axioms GI.Verification.FlagsAudit.graph_count
