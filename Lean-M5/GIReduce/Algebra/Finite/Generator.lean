import GITheory.Algebra.Finite.FixedField

/-!
# Finding a field generator by basis tests

For a degree `m` extension, the input lists are bases of Frobenius kernels.
The scan at a prime divisor `r` uses one kernel of dimension `r^v_r(m)`.
Testing against the maximal proper subfield of degree `m/r` directly avoids
building the smaller of the two kernels in A1.
-/

namespace GI.FiniteAlgebra

open Module Polynomial

theorem eq_of_maximal_divisor_tests {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (h : ∀ r ∈ m.primeFactors, ¬d ∣ m / r) : d = m := by
  by_cases hc : m / d = 1
  · have := Nat.div_mul_cancel hd
    rwa [hc, one_mul] at this
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc
  have hrm := hrd.trans (Nat.div_dvd_of_dvd hd)
  apply (h r (Nat.mem_primeFactors.mpr ⟨hr, hrm, hm⟩) _).elim
  rw [Nat.dvd_div_iff_mul_dvd hrm, mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hd).mp hrd

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]

theorem prime_basis_moved {m r : ℕ} (h : m = finrank K L) (hr : r ∈ m.primeFactors)
    {J : Type*} (b : Basis J K (fixedField K L (r ^ m.factorization r))) :
    ∃ i, frobPower K L (m/r) (b i).val ≠ (b i).val := by
  by_contra! hf
  let S := fixedField K L (r ^ m.factorization r)
  have he : (frobPower K L (m/r)).toLinearMap.comp S.val.toLinearMap = S.val.toLinearMap :=
    b.ext hf
  have hc : frobPower K S (m/r) = 1 := by
    apply AlgHom.ext
    intro x
    have h₁ : frobPower K L (m/r) x.val = x.val := LinearMap.congr_fun he x
    rw [frobPower_apply] at h₁
    rw [frobPower_apply, AlgHom.one_apply]
    exact Subtype.ext h₁
  let := Fintype.ofFinite K
  have hd : finrank K S ∣ m / r := by
    rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
    exact hc
  obtain ⟨hp, hrm, hne⟩ := Nat.mem_primeFactors.mp hr
  have hs : finrank K S = r ^ m.factorization r :=
    fixedField_finrank K L (pow_ne_zero _ hp.ne_zero) (h ▸ Nat.ordProj_dvd m r)
  rw [hs, Nat.dvd_div_iff_mul_dvd hrm, ← pow_succ'] at hd
  exact Nat.pow_succ_factorization_not_dvd hne hp hd

theorem sum_generates {m : ℕ} (h : m = finrank K L) (a : ℕ → L)
    (ha : ∀ r ∈ m.primeFactors, a r ∈ fixedField K L (r ^ m.factorization r) ∧
      frobPower K L (m/r) (a r) ≠ a r) :
    (minpoly K (∑ r ∈ m.primeFactors, a r)).natDegree = m := by
  have hm : m ≠ 0 := h ▸ finrank_pos.ne'
  refine eq_of_maximal_divisor_tests hm (h ▸ minpoly_degree_dvd K L _) ?_
  intro r hr
  rw [minpoly_degree_dvd_iff, ← Finset.add_sum_erase _ a hr, map_add, map_sum]
  have hmoved := (ha r hr).2
  have fixed (t : ℕ) (ht : t ∈ m.primeFactors.erase r) :
      frobPower K L (m/r) (a t) = a t := by
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨hp, hrm, _⟩ := Nat.mem_primeFactors.mp hr
    have hcop := ((Nat.coprime_primes (Nat.mem_primeFactors.mp ht').1 hp).mpr hne).pow_left
      (m.factorization t)
    have hd : t ^ m.factorization t ∣ m/r := hcop.dvd_of_dvd_mul_right
      (by rw [Nat.div_mul_cancel hrm]; exact Nat.ordProj_dvd _ _)
    rw [← minpoly_degree_dvd_iff]
    exact dvd_trans ((minpoly_degree_dvd_iff K L (a t) _).mpr (ha t ht').1) hd
  rw [Finset.sum_congr rfl fixed, add_left_inj]
  exact hmoved

variable [DecidableEq L]

def selectTerm (q m r : ℕ) (basis : List L) : L :=
  (basis.find? fun x => decide (x ^ (q ^ (m / r)) ≠ x)).getD 0

def generator (q m : ℕ) (bases : ℕ → List L) : L :=
  ∑ r ∈ m.primeFactors, selectTerm q m r (bases r)

def KernelBases (K : Type*) [Field K] [Algebra K L] [Finite K] (m : ℕ)
    (bases : ℕ → List L) : Prop :=
  ∀ r ∈ m.primeFactors, ∃ b : Basis (Fin (r ^ m.factorization r)) K
      (fixedField K L (r ^ m.factorization r)),
    bases r = (List.finRange _).map fun j => (b j).val

theorem kernelBases_exist (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K]
    [Finite L] (m : ℕ) (h : m = finrank K L) : ∃ bases : ℕ → List L, KernelBases K m bases := by
  classical
  have aux (r : ℕ) (hr : r ∈ m.primeFactors) :
      finrank K (fixedField K L (r ^ m.factorization r)) = r ^ m.factorization r := by
    refine fixedField_finrank K L (pow_ne_zero _ (Nat.mem_primeFactors.mp hr).1.ne_zero) ?_
    rw [← h]
    exact Nat.ordProj_dvd _ _
  let b := fun r hr => Module.finBasisOfFinrankEq K _ (aux r hr)
  refine ⟨fun r => if hr : r ∈ m.primeFactors then
      (List.finRange _).map fun j => (b r hr j).val else [], ?_⟩
  intro r hr
  exact ⟨b r hr, by simp [hr]⟩

theorem selectTerm_spec {m r : ℕ} (h : m = finrank K L) {bases : ℕ → List L}
    (hb : KernelBases K m bases) (hr : r ∈ m.primeFactors) :
    let x := selectTerm (Nat.card K) m r (bases r)
    x ∈ fixedField K L (r ^ m.factorization r) ∧ frobPower K L (m/r) x ≠ x := by
  obtain ⟨b, he⟩ := hb r hr
  dsimp only [selectTerm]
  let test := fun x : L => decide (x ^ (Nat.card K ^ (m / r)) ≠ x)
  cases hf : (bases r).find? test with
  | none =>
    obtain ⟨i, hi⟩ := prime_basis_moved h hr b
    rw [frobPower_apply] at hi
    exact (List.find?_eq_none.mp hf (b i).val
      (by rw [he]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      (decide_eq_true hi)).elim
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hmoved : x ^ (Nat.card K ^ (m / r)) ≠ x := of_decide_eq_true (List.find?_some (p := test) hf)
    rw [he] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨(b i).property, by rw [frobPower_apply]; exact hmoved⟩

theorem generator_degree {m : ℕ} (h : m = finrank K L) {bases : ℕ → List L}
    (hb : KernelBases K m bases) :
    (minpoly K (generator (Nat.card K) m bases)).natDegree = m :=
  sum_generates h _ fun _ hr => selectTerm_spec h hb hr

noncomputable def generatedBasis {m : ℕ} (h : m = finrank K L) {bases : ℕ → List L}
    (hb : KernelBases K m bases) : PowerBasis K L :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := K) _)
    ((Field.primitive_element_iff_minpoly_natDegree_eq K _).mpr ((generator_degree h hb).trans h))

theorem generatedBasis_gen {m : ℕ} (h : m = finrank K L) {bases : ℕ → List L}
    (hb : KernelBases K m bases) :
    (generatedBasis h hb).gen = generator (Nat.card K) m bases :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

end GI.FiniteAlgebra
