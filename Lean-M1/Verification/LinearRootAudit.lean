import GITheory.Group.LinearRoot.Outer

/-!
# Audit of the outer-order estimate for projective special linear groups

The action here has an arbitrary finite domain and can be in any
universe. The domain need not be transitive. No simplicity, perfection,
field size restriction, or precomputed list of automorphisms is given.
Both the automorphism count and the index of the inner group are tested
using Mathlib's concrete matrix quotient.
-/

namespace GI.LinearRootAudit

open scoped MatrixGroups

variable {F X : Type*} [Field F] [Finite F] [Finite X]

theorem arbitrary_action {m : ℕ} (hm : 2 ≤ m) (p : PSL(m,F) →* Equiv.Perm X)
    (hp : Function.Injective p) :
    Nat.card F ^ (m - 2) ≤ Nat.card X ∧
    (MulAut.conj (G := PSL(m,F))).range.index ≤ Nat.card X ^ 24 ∧
    Nat.card (MulAut PSL(m,F)) ≤ Nat.card PSL(m,F) * Nat.card X ^ 24 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  let G := PSL(n+2,F)
  have hj : (0 : Fin (n+2)) ≠ 1 := zero_ne_one
  let g := Matrix.SpecialLinearGroup.transvection hj (1 : F)
  have hg : (g : G) ≠ 1 := by
    intro h
    exact one_ne_zero ((Matrix.SpecialLinearGroup.transvection_mem_center_iff hj (1 : F)).mp
      ((QuotientGroup.eq_one_iff g).mp h))
  let : Nontrivial G := ⟨g,1,hg⟩
  let w := (Finite.equivFin X).permCongrHom
  have he : EmbedsSym (Nat.card X) G := ⟨w.toMonoidHom.comp p,w.injective.comp hp⟩
  have ho : (MulAut.conj (G := G)).range.index ≤ Nat.card X ^ 24 :=
    LinearRoot.outer he (MulEquiv.refl G)
  have hn := Nat.card_le_card_of_surjective _ (MulAut.conj (G := G)).rangeRestrict_surjective
  refine ⟨by simpa using LinearRoot.degree he,ho,?_⟩
  exact (MulAut.conj (G := G)).range.card_mul_index.ge.trans (Nat.mul_le_mul hn ho)

example (p : PSL(2,ZMod 2) →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card (MulAut PSL(2,ZMod 2)) ≤ Nat.card PSL(2,ZMod 2) * Nat.card X^24 :=
  (arbitrary_action (by decide) p hp).2.2

example (p : PSL(3,ZMod 2) →* Equiv.Perm X) (hp : Function.Injective p) :
    (MulAut.conj (G := PSL(3,ZMod 2))).range.index ≤ Nat.card X^24 :=
  (arbitrary_action (by decide) p hp).2.1

end GI.LinearRootAudit

#print axioms GI.LinearRootAudit.arbitrary_action
#print axioms GI.Simple.OuterDegree.of_non_linear
