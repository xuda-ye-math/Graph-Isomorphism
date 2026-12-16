import GITheory.Group.Height.Outer.PSp.Recognize.Final

/-!
# Independent check of symplectic transvection recognition

The classification of small conjugacy classes takes place on the
linear cover. Its input is stated with the actual conjugates and
cardinality of the vector space. The final conclusion quantifies
over every central quotient.
-/

namespace GI.Verification.PSpRecognitionAudit

open GI.Symplectic GI.Height.OuterBudget.Symp GI.Height.OuterBudget.Symp.Recognize

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    [Group T] {ℓ : E →ₗ[F] F}

theorem small (hℓ : ℓ 1 = 1) (g : Sp ℓ) (hne : g ≠ 1)
    (hp : g ^ ringChar F = 1)
    (hc : Nat.card {a : Sp ℓ // ∃ k : Sp ℓ, k * g * k⁻¹ = a} < Nat.card (E × E)) :
    (∃ v : E × E, ∃ c : F, ∀ x, g.val x = x + (c * pair ℓ v x) • v) ∨
    ((2:F) = 0 ∧ Module.finrank F E = 2 ∧
      ∃ u v : E × E, u ≠ 0 ∧ v ∉ Submodule.span F {u} ∧ pair ℓ u v = 0 ∧
        ∀ x, g.val x = x + pair ℓ u x • v + pair ℓ v x • u) := by
  let _ : Finite (Sp ℓ) := Finite.of_injective (fun g : Sp ℓ => g.val.toFun)
    (fun _ _ he => Symplectic.ext (congrFun he))
  let _ := Module.Finite.of_finite (R := F) (M := E)
  have hs : count g ⊥ < Nat.card F ^ (2 * Module.finrank F E) := by
    rw [count_zero]
    simp only [isConj_iff]
    rwa [Module.natCard_eq_pow_finrank (K := F) (V := E × E),Module.finrank_prod,
      ← two_mul] at hc
  rcases small_class hℓ hne hp hs with ⟨v,c,rfl⟩|⟨h2,hd,u,v,h,rfl⟩
  · exact Or.inl ⟨v,c,scaled_apply ℓ v c⟩
  exact Or.inr ⟨h2,hd,u,v,h.first,h.second,h.orth,fun x => by
    rw [mixed_apply h.orth,one_mul,one_mul]⟩

theorem central_image (hℓ : ℓ 1 = 1) (p : Sp ℓ →* T) (hp : Function.Surjective p)
    (hk : ∀ k : Sp ℓ, p k = 1 → ∀ y : Sp ℓ, y * k = k * y) :
    ∃ U : Subgroup (MulAut T), Nat.card (MulAut T ⧸ U) ≤ 2 ∧
      ∀ a ∈ U, ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
        a (p (scaled ℓ v c)) = p (scaled ℓ w d) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  exact recognize hℓ p hp (fun k h => Subgroup.mem_center_iff.mpr (hk k h))

theorem ordinary (hℓ : ℓ 1 = 1) (p : Sp ℓ →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (Sp ℓ))
    (h : (2:F) ≠ 0 ∨ Module.finrank F E ≠ 2)
    (a : MulAut T) (v : E × E) (c : F) :
    ∃ (w : E × E) (d : F), a (p (scaled ℓ v c)) = p (scaled ℓ w d) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  exact (Recognize.image p hℓ hp hk a v c).resolve_right
    (fun he => h.elim (fun h' => h' he.1) (fun h' => h' he.2.1))

#print axioms form_nondeg
#print axioms represents
#print axioms Recognize.send
#print axioms Recognize.incidence
#print axioms Recognize.small_count
#print axioms Recognize.rank_pos
#print axioms Recognize.fixed_perp
#print axioms Recognize.quadratic_test
#print axioms Recognize.rank_one
#print axioms Recognize.special
#print axioms Recognize.Special.conjugate
#print axioms Recognize.small_class
#print axioms small_lift
#print axioms two_classes
#print axioms recognize
#print axioms small
#print axioms central_image
#print axioms ordinary

end GI.Verification.PSpRecognitionAudit
