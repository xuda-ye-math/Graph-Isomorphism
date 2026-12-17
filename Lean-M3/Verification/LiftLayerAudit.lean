import GIReduce.Auxiliary.Radical.Conjugation
import GIReduce.Auxiliary.Radical.Recover
import GIReduce.Auxiliary.Radical.Obstruction

/-!
# From a linear rule to two actual units at the next power

This audit expands the spatial test and both coset memberships. It
also expands the modulus and checks that precisely one power has been
gained. All group labels are quantified in the same equivalence.
-/

namespace GI.Verification.LiftLayerAudit

open Module GI.Auxiliary.Radical

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] [Finite M]
    {G H : Type*} [Group G] [Group H] {L : Layer F M}
    (S : L.System G H) [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)
    (x : Basis (Fin m) F S.left.coeff) (y : Basis (Fin l) F S.right.coeff)
    (t : L.Target) (h : ∀ a, S.left.congruent S.right L.before t.u a)

theorem next_power [IsSemisimpleRing L.base] (i : G × H) :
    let P := S.conjugation d b x y t h
    (∃ f : End F (W M), Function.Bijective f ∧
      ∀ v z, f (P.left v z) = P.right (P.action.act i v) (f z)) ↔
    ∃ u v : Mˣ, (u * (S.left.lift i.1)⁻¹).val ∈ L.first ∧
      (v * (S.right.lift i.2)⁻¹).val ∈ L.second ∧
      u.val - (v * t.u).val ∈ (Ring.jacobson M)^(L.index+2) := by
  intro P
  rw [← S.first,← S.second]
  simp_rw [← L.after_eq]
  exact (S.conjugation_exact d b x y t h).2 i

#print axioms next_power
#print axioms GI.Auxiliary.Radical.Layer.Lifts.Current.spatial_exact
#print axioms GI.Auxiliary.Radical.Layer.Lifts.Current.rectangle
#print axioms GI.Auxiliary.Radical.Layer.Lifts.Current.coefficient_descent
#print axioms GI.Auxiliary.Radical.Layer.remove_correct
#print axioms GI.Auxiliary.Radical.Layer.inner
#print axioms GI.Auxiliary.Radical.Actions.ext

end GI.Verification.LiftLayerAudit
