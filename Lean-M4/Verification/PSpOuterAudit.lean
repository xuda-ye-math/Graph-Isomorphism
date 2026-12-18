import GITheory.Group.Height.Outer.PSp.Solvable

/-!
# Independent audit of the projective symplectic family

The classification-free group statement uses the matrix model and
the quotient by the range of conjugation. In all positive ranks and
all characteristics the second derived subgroup is trivial.
-/

namespace GI.Verify.PSpOuter

open Matrix GI.Height.OuterBudget.Symp GI.Symplectic

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

variable {n : ℕ} {F E T : Type*} [Field F] [Field E] [Finite F] [Finite E] [Group T]

theorem geometric [Algebra F E] {ℓ : E →ₗ[F] F} (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T)
    (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (Sp ℓ))
    (hn : 2 ≤ Module.finrank F E) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 2 ∧ ∀ a ∈ U, ∃ σ : F ≃+* F,
      ∃ g : E × E → E × E, Function.Bijective g ∧ (∀ x y, g (x+y) = g x + g y) ∧
      (∀ (c : F) (x : E × E), g (c • x) = σ c • g x) ∧
      (∃ b : F, b ≠ 0 ∧ ∀ x y, pair ℓ (g x) (g y) = b * σ (pair ℓ x y)) ∧
      ∀ v c, ∃ d, a (q (scaled ℓ v c)) = q (scaled ℓ (g v) d) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  obtain ⟨U,hu,hr⟩ := recognize hℓ q hq hk
  refine ⟨U,hu,fun a ha => ?_⟩
  obtain ⟨σ,g,hg,ho⟩ := realization hℓ q hq hk hn a (hr a ha)
  exact ⟨σ,g,g.bijective,map_add g,map_smulₛₗ g,multiplier hℓ ho,hg⟩

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem transported (e : (symplecticGroup (Fin (n+1)) F ⧸
    Subgroup.center (symplecticGroup (Fin (n+1)) F)) ≃* T) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 2 = ⊥ :=
  GI.Simple.ProjectiveSymplectic.outer_derived ⟨n,F,inferInstance,inferInstance,⟨e⟩⟩

theorem local_height {S : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    (e : (symplecticGroup (Fin (n+1)) F ⧸
      Subgroup.center (symplecticGroup (Fin (n+1)) F)) ≃* S)
    (D : Subgroup (MulAut S ⧸ (MulAut.conj (G := S)).range)) :
    GI.Height.height D ≤ 2 :=
  GI.Height.height.le_iff.mpr (GI.Height.At.derived_subgroup (transported e) D)

#print axioms geometric
#print axioms transported
#print axioms local_height
#print axioms GI.Height.OuterBudget.Symp.outer_abelian
#print axioms GI.Simple.ProjectiveSymplectic.outer_solvable
#print axioms GI.Height.OuterBudget.Low.of_symplectic
#print axioms GI.Height.OuterBudget.Estimates.of_non_symplectic

end GI.Verify.PSpOuter
