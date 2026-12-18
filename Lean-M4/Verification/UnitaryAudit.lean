import GITheory.Group.Unitary.Projective

/-!
# Standard special unitary actions

This check uses the matrix central quotient in every dimension.
The finite-field examples construct the involution itself, including
in characteristic two, and check the two scalar equations used by
the basis construction.
-/

namespace GI.Verification.UnitaryAudit

open Matrix
universe v

variable {F : Type v} [Field F] [Finite F] [StarRing F]
  {X : Type*} [Finite X] {n : ℕ}

abbrev PSU (n : ℕ) (F : Type*) [Field F] [StarRing F] :=
  specialUnitaryGroup (Fin n) F ⧸ Subgroup.center (specialUnitaryGroup (Fin n) F)

theorem action [IsSimpleGroup (PSU n F)] (hz : ∃ z : F, star z ≠ z)
    (p : PSU n F →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card (MulAut (PSU n F)) ≤ (Scales.mk (Nat.card X)).P ^ 17408 ∧
      (Nat.card (PSU n F) ≤ Nat.card X ^ 128 ∨ Simple.PairedLinear.{v,v} (PSU n F) 4) := by
  have hh : Simple.ProjectiveUnitary.{v,v} (PSU n F) :=
    ⟨n,F,inferInstance,inferInstance,inferInstance,hz,⟨MulEquiv.refl _⟩⟩
  let e := (Finite.equivFin X).permCongrHom
  have hd : EmbedsSym (Nat.card X) (PSU n F) :=
    ⟨e.toMonoidHom.comp p,e.injective.comp hp⟩
  exact ⟨hh.small_aut hd,hh.alternative hd⟩

theorem field (p : ℕ) [hp : Fact p.Prime] :
    ∃ α β : GaloisField p 2, α^p * α = -1 ∧ β + β^p = 1 := by
  let K := GaloisField p 2
  have hk : Nat.card K = p^2 := GaloisField.card p 2 (by decide)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : StarRing K :=
    { star := frobenius K p
      star_involutive := by
        intro x
        change (x^p)^p = x
        rw [← pow_mul,← pow_two,← hk,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (frobenius K p) x y).trans (mul_comm _ _)
      star_add := map_add (frobenius K p) }
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hn : star (u : K) ≠ u := by
    intro he
    have hex : u^p = u := Units.ext (show (u : K)^p = u from he)
    have hpos := hp.out.two_le
    have he' : u^(p-1) = 1 := by
      apply mul_right_cancel (b := u)
      rw [← pow_succ,Nat.sub_add_cancel (by omega),hex,one_mul]
    have hle := orderOf_le_of_pow_eq_one (by omega) he'
    rw [hu,Nat.card_units,hk] at hle
    have hpp : p < p^2 := by nlinarith
    omega
  obtain ⟨α,ha⟩ := Hermitian.norm_neg_one hn
  obtain ⟨β,hb⟩ := Hermitian.trace_one hn
  exact ⟨α,β,ha,hb⟩

example : ∃ α β : GaloisField 2 2, α^2 * α = -1 ∧ β + β^2 = 1 := field 2

example : ∃ α β : GaloisField 3 2, α^3 * α = -1 ∧ β + β^3 = 1 := field 3

end GI.Verification.UnitaryAudit

#print axioms GI.Verification.UnitaryAudit.action
#print axioms GI.Verification.UnitaryAudit.field
#print axioms GI.Hermitian.plane_action
