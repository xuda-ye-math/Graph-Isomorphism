import GITheory.Group.Classical.Remaining
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# Independent checks of the paired classical bound

Both test groups act on the full ambient linear space. The homomorphism
from the derived subgroup and the faithful finite action are supplied
separately. No generating list or recognition of a simple factor is given.
The rank-one test also uses the class counting argument over a concrete
field with known simple projective group.
-/

namespace GI.Verification.ClassicalAudit

open GI.ClassicalGroup Matrix
open scoped MatrixGroups
universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
  {F Z : Type v} [Field F] [Finite F] [AddCommGroup Z] [Module F Z] [Finite Z]
  {X : Type*} [Finite X] {k : ℕ} [NeZero k]

private theorem estimate {d : ℕ} (hd : EmbedsSym d T)
    (h : Nat.card T ≤ d^128 ∨ Simple.PairedLinear.{u,v} T 4) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 17408 := by
  rw [← show ClassicalGroup.exponent 4 = 17408 by decide]
  rcases h with h|h
  · have hp : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
    exact (Simple.aut_polynomial h).trans
      (Nat.pow_le_pow_right hp (show 128^2 ≤ ClassicalGroup.exponent 4 by decide))
  · exact h.small_aut hd

omit [Finite T] [IsSimpleGroup T] in
private theorem degree (p : T →* Equiv.Perm X) (hp : Function.Injective p) :
    EmbedsSym (Nat.card X) T := by
  let e := (Finite.equivFin X).permCongrHom
  exact ⟨e.toMonoidHom.comp p,e.injective.comp hp⟩

theorem quadratic (Q : Z → F)
    (q : ↥(⁅orthogonal (Pair k) Q,orthogonal (Pair k) Q⁆) →* T)
    (hq : Function.Surjective q) (hc : ∀ x, q x = 1 → ∀ y, x*y = y*x)
    (hz : Nat.card Z ≤ Nat.card F ^ (k*4)) (p : T →* Equiv.Perm X)
    (hp : Function.Injective p) :
    Nat.card (MulAut T) ≤ (Scales.mk (Nat.card X)).P ^ 17408 := by
  rw [pow_mul] at hz
  have hd := degree p hp
  exact estimate hd (quadratic_image Q le_rfl q hq
    (fun x hx => Subgroup.mem_center_iff.mpr fun y => (hc x hx y).symm) hz hd)

theorem hermitian (σ : F ≃+* F) (B : Z → Z → F)
    (q : ↥(⁅ClassicalGroup.unitary σ (Pair k) B,ClassicalGroup.unitary σ (Pair k) B⁆) →* T)
    (hq : Function.Surjective q) (hc : ∀ x, q x = 1 → ∀ y, x*y = y*x)
    (hz : Nat.card Z ≤ Nat.card F ^ (k*4)) (p : T →* Equiv.Perm X)
    (hp : Function.Injective p) :
    Nat.card (MulAut T) ≤ (Scales.mk (Nat.card X)).P ^ 17408 := by
  rw [pow_mul] at hz
  have hd := degree p hp
  exact estimate hd (hermitian_image σ B le_rfl q hq
    (fun x hx => Subgroup.mem_center_iff.mpr fun y => (hc x hx y).symm) hz hd)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem class_test :
    Nat.card (MulAut PSL(2,ZMod 5)) ≤ Nat.card PSL(2,ZMod 5) ^ 12 := by
  let _ := ProjectiveSpecialLinearGroup.rank_two_simple
    (F := ZMod 5) (by rw [Nat.card_eq_fintype_card,ZMod.card]; decide)
  let f := QuotientGroup.mk' (Subgroup.center SL(2,ZMod 5))
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  obtain ⟨t,ht⟩ := exists_ne (1 : PSL(2,ZMod 5))
  have hn : f ≠ 1 := by
    obtain ⟨x,rfl⟩ := hf t
    exact fun he => ht (DFunLike.congr_fun he x)
  have ho := LinearRoot.order_upper f hf
  rw [Nat.card_fin] at ho
  exact Simple.aut_of_class f hn ht ((Set.ncard_le_card _).trans ho)

theorem sign :
    let h : (0 : Fin 2) ≠ 1 := by decide
    let x : Space (Fin 2) (ZMod 5) (ZMod 5) := (![0,1],![1,0],3)
    let y := block (RingEquiv.refl (ZMod 5)) (ZMod 5)
      (SpecialLinearGroup.transvection h 1) x
    y.1 0 = 1 ∧ y.2.1 1 = 4 ∧ y.2.2 = 3 := by
  intro h x y
  unfold y
  rw [block_root]
  decide

end GI.Verification.ClassicalAudit

#print axioms GI.Verification.ClassicalAudit.quadratic
#print axioms GI.Verification.ClassicalAudit.hermitian
#print axioms GI.Verification.ClassicalAudit.class_test
#print axioms GI.Simple.RemainingAut.aut
