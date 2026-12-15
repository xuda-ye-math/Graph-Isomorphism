import GITheory.Group.Wilson.Action.Long.Generate
import Mathlib.GroupTheory.IsPerfect

/-!
# Independent checks for the two long root groups in Wilson's model

Two columns determine all four Bruhat parameters. The checks also
express generation in terms of the concrete group elements and
specialize perfectness to every standard field of degree above one.
-/

namespace GI.Verify.WilsonLong

open GI.Wilson GI.Wilson.Point

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem recover_parameters (u a b : F) (c d : Fˣ)
    (he : sigma F * long τ u * (sigma F)⁻¹ =
      long τ a * sigma F * torus τ c d * long τ b) :
    u = c ∧ a = (c : F)⁻¹ ∧ b = (c : F)⁻¹ ∧ d = c⁻¹ := by
  have column (i j : Point) :
      swap (shear τ u (swap (Pi.single i 1))) j =
        shear τ a (swap (torus τ c d (shear τ b (Pi.single i 1)))) j :=
    congrArg (fun g : Ambient F => g (Pi.single i 1) j) he
  have hc : u = c := by
    simpa [swap,second,shear,torus_apply,weight,Pi.single_apply] using column m4 bm4
  have ha : 1 = a*(c : F) := by
    simpa [swap,second,shear,torus_apply,weight,Pi.single_apply] using column m4 m4
  have hb : 1 = (c : F)*b := by
    simpa [swap,second,shear,torus_apply,weight,Pi.single_apply] using column bm4 bm4
  have hd : (0 : F) = (d : F) + a*((c : F)*b) := by
    simpa [swap,second,shear,torus_apply,weight,Pi.single_apply] using column bm4 m4
  rw [← hb,mul_one] at hd
  have hda : (d : F) = a := add_right_cancel (hd.symm.trans (CharTwo.add_self_eq_zero a).symm)
  have hca : a = (c : F)⁻¹ := eq_inv_of_mul_eq_one_left ha.symm
  refine ⟨hc,hca,eq_inv_of_mul_eq_one_right hb.symm,Units.ext ?_⟩
  rw [Units.val_inv_eq_inv_val,hda,hca]

theorem long_cell (hτ : Twist τ) (u : F) :
    (∃ a b : F, ∃ c d : Fˣ,
      sigma F * long τ u * (sigma F)⁻¹ =
        long τ a * sigma F * torus τ c d * long τ b) ↔ u ≠ 0 := by
  refine ⟨?_,long_rank_one hτ u⟩
  rintro ⟨a,b,c,d,he⟩
  rw [(recover_parameters u a b c d he).1]
  exact c.ne_zero

theorem concrete_generation [Finite F] (hτ : Twist τ) :
    Subgroup.closure {g : group τ | ∃ i ∈ ({0,7,8,15} : Set (Fin 16)),
      ∃ a b, g = elem hτ i a b} = ⊤ := by
  let K := Subgroup.closure {g : group τ | ∃ i ∈ ({0,7,8,15} : Set (Fin 16)),
    ∃ a b, g = elem hτ i a b}
  have h (i : Fin 16) (hi : i ∈ ({0,7,8,15} : Set (Fin 16))) : X hτ i ≤ K := by
    intro g hg
    obtain ⟨a,b,rfl⟩ := (mem_X_elem hτ i g).mp hg
    exact Subgroup.subset_closure ⟨i,hi,a,b,rfl⟩
  apply top_unique
  rw [← simple_generate hτ]
  exact sup_le (sup_le (sup_le (h 0 (by simp)) (h 7 (by simp))) (h 8 (by simp)))
    (h 15 (by simp))

theorem standard_perfect (m : ℕ) (hm : 0 < m) : Group.IsPerfect (standard m) := by
  let E := GaloisField 2 (2*m+1)
  have hc : Nat.card E = 2^(2*m+1) := GaloisField.card 2 (2*m+1) (by omega)
  have hf : 4 ≤ Nat.card E := by
    rw [hc]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*m+1)
  exact Subgroup.isPerfect_iff.mpr (perfect (iterate_twist hc) hf)

#print axioms long_rank_one_unit
#print axioms long_rank_one
#print axioms long_weyl_word
#print axioms sigma_generate
#print axioms long_diagonal_generate
#print axioms le_of_simple_roots
#print axioms swift_mem_of_first
#print axioms simple_generate
#print axioms swift_derived
#print axioms rootElt_derived
#print axioms perfect
#print axioms recover_parameters
#print axioms long_cell
#print axioms concrete_generation
#print axioms standard_perfect

end GI.Verify.WilsonLong
