import GIReduce.Table.Subset.Triple

/-!
# Check the subset solvers in terms of the given action

The hypotheses spell out the three-entry relation. The conclusion tests the
image of every subset, including the empty set, and counts every request
on the returned transcript. No restriction is placed on the action kernel.
-/

namespace GI.Verification.SubsetAudit

open GI.Tables GI.Tables.Subset GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (hs : listGroup s = ⊤)
  (f : ∀ q : Pair G, q.Reply)

include hs in
theorem all_subsets (c : Cells G (Finset X))
    (h : ∀ ⦃i i' j j' g h k⦄, g ∈ answers (c i j) → h ∈ answers (c i' j) →
      k ∈ answers (c i' j') → g*h⁻¹*k ∈ answers (c i j')) :
    let p := solve ρ d s c
    (∀ g : G, g ∈ answers (p.run f) ↔
      ∀ i, g ∈ answers (c i (i.map (ρ.actEquiv g).toEmbedding))) ∧
    (∀ r, p.run f = some r → 2^r.generators.length ≤ Nat.card G) ∧
    (p.requests f).length ≤ 2^(20*Fintype.card X+7) := by
  intro p
  refine ⟨?_,solve_short ρ d s c f,solve_count ρ d s c f⟩
  intro g
  rw [show answers (p.run f) = _ from solve_exact ρ d s c f hs h]
  rfl

theorem triples (c : Cells G (Finset X × Finset X × Finset X))
    (h : ∀ ⦃i i' j j' g h k⦄, g ∈ answers (c i j) → h ∈ answers (c i' j) →
      k ∈ answers (c i' j') → g*h⁻¹*k ∈ answers (c i j')) :
    let p := (tripleSolver ρ d s hs).run c
    (∀ g : G, g ∈ answers (p.run f) ↔ ∀ i j k, g ∈ answers (c (i,j,k)
      (i.map (ρ.actEquiv g).toEmbedding, j.map (ρ.actEquiv g).toEmbedding,
       k.map (ρ.actEquiv g).toEmbedding))) ∧
    (p.requests f).length ≤ 2^(24*Fintype.card X+9) := by
  intro p
  let T := tripleSolver ρ d s hs
  refine ⟨?_,(T.count c f).trans (triple_bound ρ d s hs)⟩
  intro g
  rw [show answers (p.run f) = _ from T.exact c h f]
  exact ⟨fun hg i j k => hg (i,j,k),fun hg x => hg x.1 x.2.1 x.2.2⟩

#print axioms all_subsets
#print axioms triples

end GI.Verification.SubsetAudit
