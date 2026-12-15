import GIReduce.Auxiliary.Residue.Answer

/-!
# Audit of simultaneous prescribed operators

The equations below are on all vectors of both spaces. The generator
action is a genuine linear right action. We assume no algorithm for
linear transport and supply no basis of an image algebra or its center.
The final rank test uses semisimplicity only on the source.
-/

noncomputable section

namespace GI.Verification.PrescribedAudit

open GI.Auxiliary.Residue GI.FiniteAlgebra GI.Position.Batches Module

variable {F G D W X : Type*} [Field F] [Finite F] [DecidableEq F] [Group G]
  [AddCommGroup D] [Module F D] [AddCommGroup W] [Module F W]
  [AddCommGroup X] [Module F X] {p k t n m s : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F)
  (w : Basis (Fin n) F W) (x : Basis (Fin m) F X) (c : Basis (Fin t) F D)
  (P : Rule F G D (End F W) (End F X))

def success (g : G) : Prop :=
  ∃ f : W →ₗ[F] X, Function.Bijective f ∧
    ∀ y v, f (P.left y v) = P.right (P.action.act g y) (f v)

omit [Finite F] in
theorem fixed (g : G) :
    let a := P.witness d w x c g
    (a.isSome ↔ success P g) ∧
      ∀ f, a = some f → Function.Bijective f ∧
        ∀ y v, f (P.left y v) = P.right (P.action.act g y) (f v) :=
  ⟨P.witness_iff d w x c g,fun _ h => P.witness_valid d w x c g h⟩

theorem iteration :
    let q := P.relations L d (w.end.reindex finProdFinEquiv) (x.end.reindex finProdFinEquiv) c
    q.widths.length ≤ n*n+1 ∧ ∀ a ∈ q.widths, a ≤ max t (n*n*t) :=
  ⟨P.comparisons _ _ _ _ _,P.width _ _ _ _ _⟩

theorem all [hS : IsSemisimpleRing (Algebra.adjoin F (Set.range P.left))]
    (u : D) (h₁ : P.left u = 1) (h₂ : P.right u = 1) (hu : ∀ g, P.action.act g u = u) :
    letI : IsSemisimpleRing P.subject := hS
    let z := P.decideAll L d w x c ⟨u,h₁,h₂,hu⟩
    {g | success P g} ⊆ z.set ∧
    (z.set = Set.univ ↔ ∀ g, success P g) ∧
    (z.set ≠ Set.univ → z.set = ∅ ∨
      ∃ a : GeneratorCoset G, z.set = {g | g*a.rep⁻¹ ∈ Subgroup.closure {h | h ∈ a.generators}} ∧
        a.generators.length ≤ s*s) ∧
    z.calls ≤ 2^((2*Position.BudgetTest.alternatingConstant + 2700)*max 1 s*
      Primitive.height (Primitive.height (max 1 s))) := by
  intro z
  refine ⟨z.subset,z.all,fun h => ?_,z.price⟩
  rcases z.short h with e|⟨a,ha,hb⟩
  · exact Or.inl e
  exact Or.inr ⟨a,ha.trans (Set.ext fun _ => mem_rightSet),hb⟩

#print axioms fixed
#print axioms iteration
#print axioms all
#print axioms GI.Auxiliary.Residue.Parts.classification

end GI.Verification.PrescribedAudit
