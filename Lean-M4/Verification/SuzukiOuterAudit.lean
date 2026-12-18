import GITheory.Group.Height.Outer.Suzuki.Solvable

/-!
# Independent checks of the Suzuki outer bound

The initial data are the twisting identity, a finite field for the
Sylow argument and a simple target for automorphism rigidity. The
final tests expand the matrix presentation, inner conjugations and
the numerical height of each subgroup of the outer quotient.
-/

namespace GI.Verification.SuzukiOuterAudit

open GI.Suzuki

local instance {G : Type*} [Group G] : (MulAut.conj (G := G)).range.Normal :=
  GI.Simple.inner_normal G

variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

include hπ

theorem decomposition (a b : F) (h : a ≠ 0 ∨ b ≠ 0) :
    a^2 * π a + a*b + π b ≠ 0 ∧
    ∃ (x y r s : F) (c : Fˣ),
      T F * S π a b * T F = S π x y * D π c * T F * S π r s := by
  have hn : ¬ (a = 0 ∧ b = 0) := fun he => h.elim (· he.1) (· he.2)
  exact ⟨Bruhat.nonzero hπ hn,bruhat hπ a b hn⟩

theorem triangular (g : group π) :
    (∃ a b c, g.val.val = S π a b * D π c) ∨
    ∃ a b r s c, g.val.val = S π a b * T F * (S π r s * D π c) := by
  rcases cells hπ g with ⟨a,b,c,rfl⟩|⟨a,b,k,⟨r,s,c,rfl⟩,rfl⟩
  · exact Or.inl ⟨a,b,c,rfl⟩
  exact Or.inr ⟨a,b,r,s,c,rfl⟩

theorem sylow [Finite F] :
    ∃ P : Sylow 2 (group π), ∀ g : group π,
      (g ∈ P ↔ ∃ a b, g.val.val = S π a b) ∧
      (g ∈ Subgroup.normalizer P.toSubgroup ↔ ∃ a b c, g.val.val = S π a b * D π c) := by
  obtain ⟨P,hP⟩ := U_sylow hπ
  refine ⟨P,fun g => ?_⟩
  change (g ∈ P.toSubgroup ↔ _) ∧ _
  rw [hP,normalizer_U]
  constructor
  · constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨a,b,rfl⟩
    rintro ⟨a,b,he⟩
    exact ⟨a,b,Subtype.ext (Units.ext he.symm)⟩
  constructor
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨a,b,c,rfl⟩
  rintro ⟨a,b,c,he⟩
  exact ⟨a,b,c,Subtype.ext (Units.ext he.symm)⟩

variable [Finite F]

theorem conjugation {G : Type*} [Group G] [IsSimpleGroup G]
    (e : (Subgroup.closure {g : (Matrix (Fin 4) (Fin 4) F)ˣ |
      (∃ a b, g = translation π a b) ∨ (∃ c, g = torus π c) ∨ g = reverse F}) ≃* G)
    (a b : MulAut G) : ∃ t : G, ∀ x : G, a (b x) = t * b (a x) * t⁻¹ := by
  have hh : Simple.SuzukiFamily G := ⟨F,inferInstance,inferInstance,π,hπ,⟨e⟩⟩
  let q := QuotientGroup.mk' (Simple.inner G)
  have he : q (a*b*(b*a)⁻¹) = 1 := by
    rw [map_mul,map_inv,map_mul,map_mul,isMulCommutative_iff.mp hh.outer_abelian (q a) (q b),
      mul_inv_cancel]
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff (N := Simple.inner G) _).mp he
  exact ⟨t,fun x => congrArg (fun f : MulAut G => f x) (eq_mul_inv_iff_mul_eq.mp ht).symm⟩

theorem quotient {G : Type*} [Group G] [IsSimpleGroup G] (e : group π ≃* G)
    (a b : MulAut G ⧸ (MulAut.conj (G := G)).range) : a*b = b*a :=
  isMulCommutative_iff.mp
    (Simple.SuzukiFamily.outer_abelian ⟨F,inferInstance,inferInstance,π,hπ,⟨e⟩⟩) a b

theorem local_height {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : group π ≃* G)
    (H : Subgroup (MulAut G ⧸ (MulAut.conj (G := G)).range)) :
    Height.height H ≤ 1 :=
  Height.height.le_iff.mpr (Height.OuterBudget.Fits.of_suzuki
    ⟨F,inferInstance,inferInstance,π,hπ,⟨e⟩⟩ H)

#print axioms GI.Suzuki.charP
#print axioms shift_mul
#print axioms shift_sq
#print axioms weight_surjective
#print axioms shift_diagonal
#print axioms Bruhat.nonzero
#print axioms bruhat_explicit
#print axioms bruhat
#print axioms cells
#print axioms opposite_intersection
#print axioms normalizer_U
#print axioms U_sylow
#print axioms normalize_pair
#print axioms pair_ext
#print axioms common_eq
#print axioms weights
#print axioms Weights.inner
#print axioms pair_of_fixed
#print axioms GI.Suzuki.outer_derived
#print axioms GI.Simple.SuzukiFamily.outer_derived
#print axioms GI.Simple.SuzukiFamily.outer_abelian
#print axioms GI.Simple.SuzukiFamily.outer_solvable
#print axioms GI.Height.OuterBudget.Fits.of_suzuki
#print axioms GI.Height.OuterBudget.Low.of_suzuki
#print axioms GI.Height.OuterBudget.Estimates.of_non_suzuki
#print axioms decomposition
#print axioms triangular
#print axioms sylow
#print axioms conjugation
#print axioms quotient
#print axioms local_height

end GI.Verification.SuzukiOuterAudit
