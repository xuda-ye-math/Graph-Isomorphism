import GITheory.Group.Height.Outer.Order.Classified

/-!
# Independent checks of the outer order estimates

The family checks expand the matrix quotients and the inner subgroup.
The isometry-group check asks for an arbitrary abelian quotient, including
in characteristic two. The degree checks use a supplied injective
permutation representation.
-/

namespace GI.Verify.OuterOrder

open Matrix GI.Simple GI.Height.OuterBudget

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  inner_normal T

universe u v

variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {n d : ℕ}

theorem abelian_image {A : Type*} [CommGroup A] (Q : QuadraticForm F V)
    (hq : Q.polarBilin.Nondegenerate) (p : Orthogonal.group Q →* A)
    (hp : Function.Surjective p) : Nat.card A ≤ (Nat.card F)^36 :=
  Quad.Full.abelian_quotient hq p hp

theorem symplectic (e : (symplecticGroup (Fin (n+1)) F ⧸
    Subgroup.center (symplecticGroup (Fin (n+1)) F)) ≃* T)
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f) :
    Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^24 :=
  ProjectiveSymplectic.outer ⟨n,F,inferInstance,inferInstance,⟨e⟩⟩ ⟨f,hf⟩

theorem unitary [StarRing F] {x : F} (hx : star x ≠ x)
    (e : (specialUnitaryGroup (Fin n) F ⧸ Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T)
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f) :
    Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^24 :=
  ProjectiveUnitary.outer ⟨n,F,inferInstance,inferInstance,inferInstance,⟨x,hx⟩,⟨e⟩⟩ ⟨f,hf⟩

omit [Group.IsPerfect T] in
theorem exceptional (h : ExceptionalModel T) (f : T →* Equiv.Perm (Fin d))
    (hf : Function.Injective f) :
    Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^15131214080 := by
  rw [show 15131214080 = (2*248^2)*(2+2*248^2) by decide]
  exact h.outer ⟨f,hf⟩

theorem orthogonal (Q : QuadraticForm F V) (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F V)
    (e : (Orthogonal.omegaGroup Q ⧸ Subgroup.center (Orthogonal.omegaGroup Q)) ≃* T)
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f) :
    Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^18576 := by
  rw [show 18576 = 72*(2+2*128) by decide]
  exact ProjectiveOrthogonal.outer
    ⟨F,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,Q,hQ,hn,⟨e⟩⟩ ⟨f,hf⟩

theorem classified (main : ExplicitClassification.{u})
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f) :
    Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^(2^34) :=
  main.outer_order T d ⟨f,hf⟩

theorem automorphisms (main : ExplicitClassification.{u})
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f) :
    Nat.card (MulAut T) ≤ d^(2^34) * Nat.card T := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner T)]
  exact Nat.mul_le_mul (classified main f hf)
    (Nat.card_congr (show T ≃* inner T from MonoidHom.ofInjective conj_injective).toEquiv).symm.le

theorem solvable_factor (main : ExplicitClassification.{u})
    (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f)
    (D : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range)) :
    4 * abelianOrder D ≤ d^(2+2^34) :=
  (Nat.mul_le_mul_left 4 (le_outerMax D)).trans (main.outer_order.degree T d ⟨f,hf⟩)

#print axioms orthogonal
#print axioms classified
#print axioms automorphisms
#print axioms solvable_factor
#print axioms GI.Simple.ExplicitClassification.outer_order
#print axioms GI.Simple.ClassicalFamily.outer
#print axioms GI.Simple.ProjectiveOrthogonal.outer
#print axioms Quad.cone
#print axioms Quad.on_affine
#print axioms abelian_image
#print axioms symplectic
#print axioms unitary
#print axioms exceptional
#print axioms Quad.Full.similarity_count
#print axioms Quad.outer_degree_of_semilinear
#print axioms ProjectiveOrthogonal.bound_or_cover
#print axioms GI.Simple.OuterOrder.degree

end GI.Verify.OuterOrder
