import GITheory.Group.Primitive.Quartic.Order
import GITheory.Group.Simple.Subnormal

/-!
# Independent checks of the localized primitive order bound

Expand the section condition and the exponent. Test an arbitrary
permutation section, the exceptional alternating group of degree six,
and arbitrary kernels of actions of subgroups. The final calculation
checks the fourth power at the binary request scale.
-/

namespace GI.Verify.QuarticPrimitive

open Equiv Quartic

variable {d n k : ℕ}

/-- No chosen simple model or assumption about outer automorphisms. -/
theorem simple_section {S : Type} [Group S] [IsSimpleGroup S] (hs : ¬ IsMulCommutative S)
    (K : Subgroup (Perm (Fin d))) (f : K →* S) (hf : Function.Surjective f) :
    Nat.card (MulAut S) ≤ 2 ^ (9409 * d^2) := by
  have : Finite S := Finite.of_surjective f hf
  have := Simple.perfect_of_nonabelian hs
  have h : IsSection (Perm (Fin d)) S := ⟨K,f,hf⟩
  exact simple_automorphisms (h.embedsSym_perm (Nat.card_fin d).le)

theorem alternating_six :
    Nat.card (MulAut (alternatingGroup (Fin 6))) ≤ 2 ^ (9409 * 6^2) := by
  have h : 5 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
  have := alternatingGroup.isSimpleGroup h
  have := Alternating.perfect h
  exact simple_automorphisms
    ⟨(alternatingGroup (Fin 6)).subtype,(alternatingGroup (Fin 6)).subtype_injective⟩

theorem localized (G : Subgroup (Perm (Fin n)))
    (h : ∀ (S : Type) [Group S] [IsSimpleGroup S],
      ∀ (K : Subgroup G) (f : K →* S), Function.Surjective f → ¬ IsMulCommutative S →
        ∃ e : S →* Perm (Fin d), Function.Injective e)
    (H : Subgroup (Perm (Fin n))) (hH : H ≤ G) (φ : H →* Perm (Fin k))
    (hk : 2 ≤ k) (hkn : k ≤ n) (hp : MulAction.IsPreprimitive φ.range (Fin k)) :
    Nat.card φ.range ≤ k ^ (9409 * d^2 + Nat.log 2 n + 1) := by
  have hg : Gamma d G := by
    refine ⟨inferInstance,?_⟩
    rintro S _ _ ⟨K,f,hf⟩
    exact h S K f hf
  exact primitive_order hg H hH k φ hk hkn hp

/-- At the request scale the local bound has a quartic binary exponent. -/
theorem request (hd : 5 ≤ d) (hn : n ≤ 2 ^ (d^2))
    {G : Subgroup (Perm (Fin n))} (hg : GammaHat d G)
    (H : Subgroup (Perm (Fin n))) (hH : H ≤ G) (φ : H →* Perm (Fin k))
    (hk : 2 ≤ k) (hkn : k ≤ n) (hp : MulAction.IsPreprimitive φ.range (Fin k)) :
    Nat.card φ.range ≤ 2 ^ (9411 * d^4) := by
  have hl := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at hl
  have he : primitiveExponent d n ≤ 9411 * d^2 := by
    have : 0 < d^2 := Nat.pow_pos (by omega)
    unfold primitiveExponent
    omega
  refine (primitive_order hg.gamma H hH k φ hk hkn hp).trans ?_
  refine (Nat.pow_le_pow_left (hkn.trans hn) _).trans ?_
  refine (Nat.pow_le_pow_right (by positivity) he).trans ?_
  rw [← pow_mul,show d^2 * (9411 * d^2) = 9411 * d^4 by ring]

#print axioms primitive_of_preprimitive
#print axioms simple_automorphisms
#print axioms power_subgroup_order
#print axioms power_automorphisms
#print axioms transitive_order
#print axioms faithful_order
#print axioms primitive_image_order
#print axioms primitive_order
#print axioms simple_section
#print axioms alternating_six
#print axioms localized
#print axioms request

end GI.Verify.QuarticPrimitive
