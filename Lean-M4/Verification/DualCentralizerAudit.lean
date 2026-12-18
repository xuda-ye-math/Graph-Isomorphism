import GITheory.Abelian.Heavy.Dual.Log

/-!
# Independent checks of the dual inequalities

Only invariance of subspaces of the ambient representation is tested.
No complete reducibility, splitting field, local faithfulness or
primitive action hypothesis is supplied.
-/

namespace GI.Verification.DualCentralizerAudit

open Subgroup GI.Abelian.Heavy

section General

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    [Nontrivial V] (H : Subgroup (V ≃ₗ[F] V))
    (hi : ∀ U : Submodule F V, (∀ g : H, ∀ x ∈ U, g.val x ∈ U) → U = ⊥ ∨ U = ⊤)

include hi

theorem two_normal (A B : Subgroup H) [A.Normal] [B.Normal]
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card A ^ r ≤ Nat.card V ^ s ∧
      Nat.card B ^ s ≤ Nat.card V ^ r :=
  Dual.commuting ⟨inferInstance,hi⟩
    (fun b hb => mem_centralizer_iff.mpr (fun a ha => hc a ha b hb))

theorem centralizer (N : Subgroup H) [N.Normal] :
    (Real.logb 2 (Nat.card N) * Real.logb 2 (Nat.card (Subgroup.centralizer (N : Set H))) ≤
      (Real.logb 2 (Nat.card V)) ^ 2) ∧
    (∀ a b : ℕ, Nat.card V ^ b < Nat.card N ^ a →
      Nat.card (Subgroup.centralizer (N : Set H)) ^ b < Nat.card V ^ a) ∧
    (Nat.card V < Nat.card N → Nat.card (Subgroup.centralizer (N : Set H)) < Nat.card V) :=
  ⟨Normalizer.dual_log ⟨inferInstance,hi⟩ N,
    fun _ _ => Normalizer.dual_threshold ⟨inferInstance,hi⟩ N,
    Normalizer.dual_strict ⟨inferInstance,hi⟩ N⟩

theorem abelian (N : Subgroup H) [N.Normal] (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    Nat.card N ≤ Nat.card V := by
  have : Finite (V ≃ₗ[F] V) := Finite.of_injective (fun g : V ≃ₗ[F] V => (g : V → V))
    (fun _ _ he => LinearEquiv.ext (congrFun he))
  have h : N ≤ Subgroup.centralizer (N : Set H) :=
    fun b hb => mem_centralizer_iff.mpr (fun a ha => hc a ha b hb)
  by_contra! hl
  exact hl.not_ge ((Subgroup.card_le_of_le h).trans (Normalizer.dual ⟨inferInstance,hi⟩ N hl))

end General

theorem prime_field {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Nontrivial V] (H : Subgroup (V ≃ₗ[ZMod p] V))
    (hi : ∀ U : Submodule (ZMod p) V, (∀ g : H, ∀ x ∈ U, g.val x ∈ U) → U = ⊥ ∨ U = ⊤)
    (N : Subgroup H) [N.Normal] :
    Real.logb 2 (Nat.card N) * Real.logb 2 (Nat.card (Subgroup.centralizer (N : Set H))) ≤
      (Module.finrank (ZMod p) V * Real.logb 2 p) ^ 2 := by
  have h := (centralizer H hi N).1
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V),
    Nat.card_eq_fintype_card (α := ZMod p),ZMod.card,Nat.cast_pow,Real.logb_pow] at h
  exact h

#print axioms two_normal
#print axioms centralizer
#print axioms abelian
#print axioms prime_field
#print axioms GI.Abelian.Heavy.Dual.translates
#print axioms GI.Abelian.Heavy.Dual.homogeneous
#print axioms GI.Abelian.Heavy.Normalizer.dual_powers
#print axioms GI.Abelian.Heavy.Normalizer.dual_threshold
#print axioms GI.Abelian.Heavy.Normalizer.dual_log
#print axioms GI.Abelian.Heavy.Normalizer.dual

end GI.Verification.DualCentralizerAudit
