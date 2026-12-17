import GITheory.Algebra.Finite.Fields

/-!
# Extensions of characteristic prime degree

A nonzero trace forces Frobenius to translate a root by a nonzero constant.
Every finite extension containing that root consequently has degree divisible
by the characteristic. Applying this to each irreducible factor proves
irreducibility of the whole defining polynomial.
-/

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [CharP K p]

theorem translation_iterate {x : L} {a : K} (h : x ^ p - x = algebraMap K L a) (n : ℕ) :
    x ^ (p ^ n) = x + ∑ i ∈ Finset.range n, algebraMap K L (a ^ (p ^ i)) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_mul, sub_eq_iff_eq_add'.mp h, add_pow_char_pow, ih,
      Finset.sum_range_succ, map_pow, add_assoc]

variable [Finite K] [Algebra (ZMod p) K]

theorem translation_trace {x : L} {a : K} (h : x ^ p - x = algebraMap K L a) :
    x ^ Nat.card K = x +
      algebraMap K L (algebraMap (ZMod p) K (Algebra.trace (ZMod p) K a)) := by
  rw [← FiniteField.pow_finrank_eq_natCard p K, translation_iterate h,
    FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, map_sum]

theorem translation_degree [Finite L] {x : L} {c : K} (hc : c ≠ 0)
    (h : x ^ Nat.card K = x + algebraMap K L c) : p ∣ finrank K L := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  have hq := FiniteField.pow_finrank_eq_natCard p K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hi (n : ℕ) : x ^ (Nat.card K ^ n) = x + n • algebraMap K L c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_mul, h]
      have hh : (x + algebraMap K L c) ^ (Nat.card K ^ n) =
          x ^ (Nat.card K ^ n) + (algebraMap K L c) ^ (Nat.card K ^ n) := by
        rw [← hq, ← pow_mul, add_pow_char_pow]
      have h' : c ^ (Nat.card K ^ n) = c := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_pow _ _
      rw [hh, ih, ← map_pow, h', succ_nsmul, add_assoc]
  have ht := hi (finrank K L)
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, FiniteField.pow_card,
    eq_comm, add_eq_left, nsmul_eq_mul] at ht
  exact (CharP.cast_eq_zero_iff L p _).mp ((mul_eq_zero.mp ht).resolve_right ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc))

/-- The monic polynomial used in the characteristic-prime step. -/
noncomputable def artinSchreier (p : ℕ) (a : K) : K[X] := X ^ p - (X + C a)

omit [CharP K p] [Finite K] [Algebra (ZMod p) K] in
theorem artinSchreier_degree (a : K) :
    (artinSchreier p a).Monic ∧ (artinSchreier p a).natDegree = p := by
  have h : (X + C a).natDegree < (X ^ p : K[X]).natDegree := by
    rw [natDegree_X_add_C, natDegree_X_pow]
    exact (Fact.out : p.Prime).one_lt
  exact ⟨(monic_X_pow p).sub_of_left (degree_lt_degree h),
    (natDegree_sub_eq_left_of_natDegree_lt h).trans (natDegree_X_pow _)⟩

theorem artinSchreier_irreducible {a : K} (ha : Algebra.trace (ZMod p) K a ≠ 0) :
    Irreducible (artinSchreier p a) := by
  obtain ⟨hm, hd⟩ := artinSchreier_degree (p := p) a
  obtain ⟨g, hg, hi, hdiv⟩ := exists_monic_irreducible_factor (artinSchreier p a)
    (not_isUnit_of_natDegree_pos _ (hd.symm ▸ (Fact.out : p.Prime).pos))
  let : Fact (Irreducible g) := ⟨hi⟩
  let := hg.finite_adjoinRoot
  let : Finite (AdjoinRoot g) := Module.finite_of_finite K
  have hr : (aeval (AdjoinRoot.root g)) (artinSchreier p a) = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hdiv
  simp only [artinSchreier, map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero] at hr
  have ht := translation_trace (p := p) (a := a) (sub_eq_iff_eq_add'.mpr hr)
  have hp := translation_degree (p := p) ((map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr ha) ht
  have hn : finrank K (AdjoinRoot g) = g.natDegree := finrank_quotient_span_eq_natDegree
  rw [hn] at hp
  rw [eq_of_monic_of_dvd_of_natDegree_le hg hm hdiv
    (hd.le.trans (Nat.le_of_dvd hi.natDegree_pos hp))]
  exact hi

theorem artinSchreier_step {ι : Type*} (b : Basis ι (ZMod p) K) :
    ∃ i, (artinSchreier p (b i)).Monic ∧
      (artinSchreier p (b i)).natDegree = p ∧ Irreducible (artinSchreier p (b i)) := by
  obtain ⟨i, hi⟩ := trace_basis_witness b (one_ne_zero : (1 : K) ≠ 0)
  rw [one_mul] at hi
  obtain ⟨hm, hd⟩ := artinSchreier_degree (p := p) (b i)
  exact ⟨i, hm, hd, artinSchreier_irreducible hi⟩

end GI.FiniteAlgebra
