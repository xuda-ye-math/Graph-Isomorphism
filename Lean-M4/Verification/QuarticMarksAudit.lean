import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Abelian.Preliminary.Quartic.Marks.Numbered
import GITheory.Group.Classification.Explicit

/-!
# Independent tests of the heavy-component actions

The first test fixes the exceptional exponent from the single model
hypothesis. The other two use numbered elements instead, and compare
arbitrary automorphisms or arbitrary conjugates on the accepted subgroup.
-/

namespace GI.Verify.QuarticMarks

open GI.Abelian.Heavy Subgroup

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} [E.Normal]
    {d : ℕ} (h : Accept E) (hg : GammaHat d K)
include h hg

theorem small (main : GI.CFSG.Factors) :
    ∃ n ≤ (Nat.clog 2 (Nat.card K) + 1) *
        (Scales.mk d).P ^ (33 + max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)),
      ∃ ρ : MulAut K →* Equiv.Perm (Fin n), ∀ x y : K,
        ρ (MulAut.conj x) = ρ (MulAut.conj y) ↔
          y⁻¹ * x ∈ centralizer (E : Set K) := by
  obtain ⟨n,hn,ρ,hρ⟩ := h.marks main.aut.order hg
  refine ⟨n,hn,ρ,fun x y => ?_⟩
  rw [← hρ, map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one, eq_comm]

theorem factorial :
    ∃ n ≤ Nat.clog 2 (Nat.card K) * d.factorial,
      ∃ ρ : MulAut E →* Equiv.Perm (Fin n), ∀ g f, ρ g = ρ f ↔ ∀ x, g x = f x := by
  obtain ⟨n,hn,ρ,hρ⟩ := h.numbered_display hg
  exact ⟨n,hn,ρ,fun g f => hρ.eq_iff.trans ⟨DFunLike.congr_fun, MulEquiv.ext⟩⟩

theorem pair :
    ∃ n ≤ Nat.clog 2 (Nat.card K) * 2 ^ (d ^ 2),
      ∃ ρ : K →* Equiv.Perm (Fin n), ∀ x y : K,
        ρ x = ρ y ↔ ∀ z ∈ E, x * z * x⁻¹ = y * z * y⁻¹ := by
  obtain ⟨n,hn,π,hπ⟩ := h.numbered_marks hg
  exact ⟨n,hn,π.comp MulAut.conj,fun x y => hπ (MulAut.conj x) (MulAut.conj y)⟩

#print axioms GI.Abelian.Heavy.Marks.faithful
#print axioms GI.Abelian.Heavy.Marks.display
#print axioms GI.Abelian.Heavy.Marks.count
#print axioms GI.Abelian.Heavy.Marks.lift
#print axioms GI.Abelian.Heavy.Accept.marks
#print axioms GI.Abelian.Heavy.Accept.numbered_marks
#print axioms small
#print axioms factorial
#print axioms pair

end GI.Verify.QuarticMarks
