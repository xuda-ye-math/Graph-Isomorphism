import GIReduce.Algebra.Finite.Generator

/-!
# Choosing Frobenius-kernel elements without a kernel basis

The relative trace onto a finite subfield is surjective. Its values on the
ambient basis therefore span that subfield, even when the characteristic
divides the trace length. Scanning those values removes the kernel-basis
input from the generator search and gives a basis for the subfield used in
a prime-degree extension step.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite K] [Finite L] {m : ℕ}

def projectSum (q d t : ℕ) (x : L) : L :=
  ∑ j ∈ Finset.range t, x ^ (q ^ (d * j))

omit [Finite K] in
theorem projectSum_eq (S : IntermediateField K L) (hd : finrank K S = d)
    (ht : finrank S L = t) (x : L) :
    projectSum (Nat.card K) d t x = ((Algebra.trace S L x : S) : L) := by
  change _ = algebraMap S L _
  rw [FiniteField.algebraMap_trace_eq_sum_pow, ht, projectSum,
    Module.natCard_eq_pow_finrank (K := K) (V := S), hd]
  simp only [pow_mul]

theorem projectSum_moved (S : IntermediateField K L) (hd : finrank K S = d)
    (ht : finrank S L = t) (hn : ¬d ∣ n) (b : Basis (Fin m) K L) :
    ∃ i, frobPower K L n (projectSum (Nat.card K) d t (b i)) ≠
      projectSum (Nat.card K) d t (b i) := by
  by_contra! h
  let u := S.val.toLinearMap.comp ((Algebra.trace S L).restrictScalars K)
  have he : (frobPower K L n).toLinearMap.comp u = u := by
    apply b.ext
    intro i
    specialize h i
    rw [projectSum_eq S hd ht] at h
    exact h
  have hall (x : S) : frobPower K L n x.val = x.val := by
    obtain ⟨y, rfl⟩ := Algebra.trace_surjective S L x
    exact LinearMap.congr_fun he y
  let := Fintype.ofFinite K
  apply hn
  rw [← hd, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
  change frobPower K S n = 1
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  rw [frobPower_apply, AlgHom.one_apply, IntermediateField.coe_pow]
  exact (frobPower_apply K L n _).symm.trans (hall x)

variable [DecidableEq L]

def outside (q d t n : ℕ) (v : Fin m → L) : L :=
  let ys := (List.finRange m).map fun i => projectSum q d t (v i)
  (ys.find? fun y => decide (y ^ (q ^ n) ≠ y)).getD 0

theorem outside_spec (S : IntermediateField K L) (hd : finrank K S = d)
    (ht : finrank S L = t) (hn : ¬d ∣ n) (b : Basis (Fin m) K L) :
    let y := outside (Nat.card K) d t n b
    y ∈ S ∧ frobPower K L n y ≠ y := by
  let ys := (List.finRange m).map fun i => projectSum (Nat.card K) d t (b i)
  let test := fun y : L => decide (y ^ (Nat.card K ^ n) ≠ y)
  dsimp only [outside]
  cases h : ys.find? test with
  | none =>
    obtain ⟨i, hi⟩ := projectSum_moved S hd ht hn b
    rw [frobPower_apply] at hi
    exact (List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      (decide_eq_true hi)).elim
  | some y =>
    have hy : y ^ (Nat.card K ^ n) ≠ y := of_decide_eq_true (List.find?_some (p := test) h)
    refine ⟨?_, by rw [frobPower_apply]; exact hy⟩
    change y ∈ S
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    rw [projectSum_eq S hd ht]
    exact (Algebra.trace S L (b i)).property

def projectedGenerator (q : ℕ) (v : Fin m → L) : L :=
  ∑ r ∈ m.primeFactors,
    outside q (r ^ m.factorization r) (m / (r ^ m.factorization r)) (m / r) v

theorem projectedGenerator_degree (b : Basis (Fin m) K L) :
    (minpoly K (projectedGenerator (Nat.card K) b)).natDegree = m := by
  have hm : finrank K L = m := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  refine sum_generates hm.symm _ (fun r hr => ?_)
  obtain ⟨hp, hdr, hne⟩ := Nat.mem_primeFactors.mp hr
  let d := r ^ m.factorization r
  let S := fixedField K L d
  have hd : finrank K S = d :=
    fixedField_finrank K L (pow_ne_zero _ hp.ne_zero) (hm ▸ Nat.ordProj_dvd m r)
  have ht : finrank S L = m / d := by
    rw [← hm, ← finrank_mul_finrank K S, hd, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hn : ¬d ∣ m / r := by
    rw [Nat.dvd_div_iff_mul_dvd hdr]
    unfold d
    rw [← pow_succ']
    exact Nat.pow_succ_factorization_not_dvd hne hp
  exact outside_spec S hd ht hn b

def projectedBasis (b : Basis (Fin m) K L) : PowerBasis K L :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := K) _)
    ((Field.primitive_element_iff_minpoly_natDegree_eq K _).mpr
      ((projectedGenerator_degree b).trans
        ((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm))

theorem projectedBasis_gen (b : Basis (Fin m) K L) :
    (projectedBasis b).gen = projectedGenerator (Nat.card K) b :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

section Prime

variable {r t : ℕ} (S : IntermediateField K L) (hr : r.Prime) (hd : finrank K S = r)
    (ht : finrank S L = t) (b : Basis (Fin m) K L)

def primeGenerator : S :=
  ⟨outside (Nat.card K) r t 1 b, (outside_spec S hd ht (mt Nat.eq_one_of_dvd_one hr.ne_one) b).1⟩

theorem primeGenerator_degree :
    (minpoly K (primeGenerator S hr hd ht b)).natDegree = r := by
  have h := minpoly_degree_dvd K S (primeGenerator S hr hd ht b)
  rw [hd, Nat.dvd_prime hr] at h
  refine h.resolve_left ?_
  intro he
  have hx := (minpoly_degree_dvd_iff K S (primeGenerator S hr hd ht b) 1).mp he.dvd
  have hm := (outside_spec S hd ht (mt Nat.eq_one_of_dvd_one hr.ne_one) b).2
  apply hm
  rw [frobPower_apply]
  rw [frobPower_apply] at hx
  exact congrArg Subtype.val hx

def primeSubfieldBasis : PowerBasis K S :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := K) _)
    ((Field.primitive_element_iff_minpoly_natDegree_eq K _).mpr
      ((primeGenerator_degree S hr hd ht b).trans hd.symm))

theorem primeSubfieldBasis_gen :
    ((primeSubfieldBasis S hr hd ht b).gen : L) = outside (Nat.card K) r t 1 b := by
  rw [primeSubfieldBasis, PowerBasis.ofAdjoinSimpleEqTop_gen]
  rfl

end Prime
end GI.FiniteAlgebra
