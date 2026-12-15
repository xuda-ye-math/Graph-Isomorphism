import GITheory.Group.Wilson.Action.Suzuki.RankOne

/-!
# Checks for the short rank-one subgroup

Read both zero coordinates from the transformed alternating form,
spell out the norm and the two pairs of parameters, and test the
generation statements inside any subgroup containing both roots.
-/

namespace GI.Verification.WilsonShortCellAudit

open Wilson Wilson.Point Matrix

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem central_entries (hτ : Twist τ) (u v : F) (x : Space F) :
    let A := ShortCell.form x
    let B := Suzuki.S τ u v
    let C := Bᵀ * A * B
    C 0 3 = x z + u*x p1 + v*x p2 ∧ C 1 2 = x z + u*x p1 + v*x p2 + x az := by
  dsimp only
  rw [← (ShortCell.translation hτ u v).alt]
  exact ⟨rfl,rfl⟩

theorem explicit_parameters (hτ : Twist τ) (u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    let m := u * τ u + v
    let n := u^2 * τ u + u*v + τ v
    ∃ t : Fˣ, t.val = n ∧ rho F * swift hτ u v * (rho F)⁻¹ =
      swift hτ (m/n) (v / τ n) * rho F * torus τ 1 t * swift hτ (v/n) (u/n) := by
  have hn := Suzuki.Bruhat.nonzero hτ (a := u) (b := v)
    (fun he => h.elim (fun hu => hu he.1) (fun hv => hv he.2))
  exact ⟨Units.mk0 _ hn,rfl,short_factorization hτ u v _ rfl⟩

theorem reflection_word (hτ : Twist τ) :
    swift hτ 1 0 * (rho F * swift hτ 0 1 * (rho F)⁻¹) * swift hτ 1 1 = rho F := by
  have ht : torus τ 1 1 = 1 := by
    apply LinearEquiv.ext
    intro x
    funext i
    change torus τ 1 1 x i = x i
    cases i <;> simp [torus_apply,weight,image_apply]
  have hw := short_factorization hτ 0 1 1 (by simp [Suzuki.Bruhat.N])
  simp [ht,Suzuki.Bruhat.M,Suzuki.Bruhat.N] at hw
  have hs : swift hτ 1 0 * swift hτ 1 1 = 1 := by
    rw [swift_mul]
    simp [CharTwo.add_self_eq_zero,swift_zero]
  rw [hw,← mul_assoc,← mul_assoc,hs,one_mul,mul_assoc,hs,mul_one]

theorem generated (hτ : Twist τ) (H : Subgroup (Ambient F))
    (hpos : ∀ u v, swift hτ u v ∈ H)
    (hneg : ∀ u v, rho F * swift hτ u v * (rho F)⁻¹ ∈ H) :
    rho F ∈ H ∧ ∀ t : Fˣ, torus τ 1 t ∈ H := by
  have hp : ShortCell.pair hτ ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro g (⟨u,v,rfl⟩ | ⟨u,v,rfl⟩)
    · exact hpos u v
    exact hneg u v
  exact ⟨hp (rho_generate hτ),fun t => hp (short_torus_generate hτ t)⟩

#print axioms ShortCell.coordinates
#print axioms ShortCell.Acts.mul
#print axioms ShortCell.Acts.eq
#print axioms ShortCell.reversal
#print axioms ShortCell.diagonal
#print axioms ShortCell.translation
#print axioms short_factorization
#print axioms short_rank_one
#print axioms ShortCell.middle_mem
#print axioms rho_generate
#print axioms short_torus_generate
#print axioms central_entries
#print axioms explicit_parameters
#print axioms reflection_word
#print axioms generated

end GI.Verification.WilsonShortCellAudit
