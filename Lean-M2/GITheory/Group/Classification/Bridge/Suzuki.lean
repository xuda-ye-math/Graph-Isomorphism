import GITheory.Group.Suzuki.Twist
import Mathlib.Algebra.CharP.CharAndCard
import CFSG.Blueprint.Catalog

/-!
# Comparing the two Suzuki presentations

The groups live in the same four-dimensional general linear group. The
translations and reversal agree directly. For a field of order `2^(2*a+1)`,
the torus parameter `l` in the catalogue corresponds to `c = l^(2^a)` in
the local presentation. Raising `c` to `2^(a+1)` recovers `l`.
-/

namespace GI.Simple.SuzukiBridge

open _root_.CFSG.Blueprint

variable {a : ℕ} {K : Type} [Field K]

private theorem translation_eq (π : K ≃+* K) (hπ : ∀ x, π x = x ^ 2 ^ (a+1)) (u v : K) :
    suzukiS a u v = Suzuki.S π u v := by
  unfold suzukiS suzukiN Suzuki.S
  rw [hπ u,hπ v,pow_add u (2 ^ (a+1)) 2,pow_add u (2 ^ (a+1)) 1,pow_one,
    mul_comm _ (u ^ 2),mul_comm _ u]

private theorem reversal_eq : suzukiW K = Suzuki.T K := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable [Finite K]

private theorem inverse_powers (hc : Nat.card K = 2 ^ (2*a+1)) (l : Kˣ) :
    (l ^ 2 ^ a) ^ 2 ^ (a+1) = l ∧ (l ^ 2 ^ (a+1)) ^ 2 ^ a = l := by
  let _ := Fintype.ofFinite K
  rw [← pow_mul,← pow_mul,mul_comm (2 ^ (a+1)) (2 ^ a),← pow_add,
    show a + (a+1) = 2*a+1 by omega,← hc,Nat.card_eq_fintype_card,and_self]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,FiniteField.pow_card]

private theorem diagonal_eq (hc : Nat.card K = 2 ^ (2*a+1))
    (π : K ≃+* K) (hπ : ∀ x, π x = x ^ 2 ^ (a+1)) (l : Kˣ) :
    suzukiD a l = Suzuki.D π (l ^ 2 ^ a) := by
  have hl : π (l ^ 2 ^ a : Kˣ).val = l.val := by
    rw [hπ,← Units.val_pow_eq_pow_val,(inverse_powers hc l).1]
  unfold suzukiD Suzuki.D
  rw [hl,show (-1 - (2 ^ a : ℤ)) = -(1 + (2 ^ a : ℤ)) by ring,
    zpow_neg,zpow_neg,zpow_add,zpow_one,
    show (2 ^ a : ℤ) = ((2 ^ a : ℕ) : ℤ) by simp,zpow_natCast,
    Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val,Units.val_mul,mul_comm l.val]

/-- The parameter change gives both inclusions of the generating sets. -/
theorem group_eq (hc : Nat.card K = 2 ^ (2*a+1)) [CharP K 2] :
    suzukiGroup a K = Suzuki.group (iterateFrobeniusEquiv K 2 (a+1)) := by
  let π := iterateFrobeniusEquiv K 2 (a+1)
  have hπ : ∀ x, π x = x ^ 2 ^ (a+1) := fun _ => rfl
  unfold suzukiGroup Suzuki.group
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro (⟨u,v,h⟩ | ⟨l,h⟩ | h)
    · exact Or.inl ⟨u,v,Units.ext (h.trans (translation_eq π hπ u v))⟩
    · exact Or.inr (Or.inl ⟨l ^ 2 ^ a,Units.ext (h.trans (diagonal_eq hc π hπ l))⟩)
    · exact Or.inr (Or.inr (Units.ext (h.trans reversal_eq)))
  · rintro (⟨u,v,rfl⟩ | ⟨c,rfl⟩ | rfl)
    · exact Or.inl ⟨u,v,(translation_eq π hπ u v).symm⟩
    · refine Or.inr (Or.inl ⟨c ^ 2 ^ (a+1),?_⟩)
      rw [diagonal_eq hc π hπ,(inverse_powers hc c).2]
      rfl
    · exact Or.inr (Or.inr reversal_eq.symm)

/-- A Suzuki witness in the catalogue supplies the local matrix group,
with the inverse of the catalogue isomorphism. -/
theorem coverage {T : Type} [Group T] {p f : ℕ} (h : SuzukiModel T p f) :
    SuzukiFamily.{0,0} T := by
  obtain ⟨-,a,-,K,_,_,rfl,hc,⟨e⟩⟩ := h
  let _ := Fintype.ofFinite K
  let _ : CharP K 2 := charP_of_card_eq_prime_pow
    (show Fintype.card K = 2 ^ (2*a+1) by rw [← Nat.card_eq_fintype_card,hc])
  exact ⟨K,inferInstance,inferInstance,iterateFrobeniusEquiv K 2 (a+1),
    Suzuki.twist hc,⟨(MulEquiv.subgroupCongr (group_eq hc).symm).trans e.symm⟩⟩

end GI.Simple.SuzukiBridge
