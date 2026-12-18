import GIReduce.Algebra.Finite.RootChain
import GITheory.Algebra.Finite.ArtinSchreier
import GITheory.Algebra.Finite.FixedField
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Prime-degree field construction

At the characteristic, a basis scan gives an Artin–Schreier polynomial.
For a different prime, use the first irreducible factor of the geometric
sum to adjoin a nontrivial root of unity, then the bounded root chain to
obtain a Kummer polynomial. The degree-`r` output is a Frobenius kernel in
the resulting tower of relative degree at most `r(r-1)`.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Finite K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] {e : ℕ}

def traceEntry (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) : K :=
  (((List.finRange e).map v).find? fun x => decide (traceSum p K e x ≠ 0)).getD 0

theorem traceEntry_spec (b : Basis (Fin e) (ZMod p) K) :
    Algebra.trace (ZMod p) K (traceEntry p b) ≠ 0 := by
  have hd : e = finrank (ZMod p) K := ((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm
  have h (x : K) : traceSum p K e x ≠ 0 ↔ Algebra.trace (ZMod p) K x ≠ 0 := by
    rw [hd, traceSum_field, map_ne_zero_iff _ (algebraMap (ZMod p) K).injective]
  let test := fun x : K => decide (traceSum p K e x ≠ 0)
  unfold traceEntry
  cases ht : ((List.finRange e).map b).find? test with
  | none =>
    obtain ⟨i, hi⟩ := trace_basis_witness b (one_ne_zero : (1 : K) ≠ 0)
    rw [one_mul] at hi
    exact (List.find?_eq_none.mp ht (b i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      (decide_eq_true ((h _).mpr hi))).elim
  | some x =>
    exact (h x).mp (of_decide_eq_true (List.find?_some (p := test) ht))

theorem characteristicStep (b : Basis (Fin e) (ZMod p) K) :
    let f := artinSchreier p (traceEntry p b)
    f.Monic ∧ Irreducible f ∧ f.natDegree = p := by
  let := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h := artinSchreier_degree (p := p) (traceEntry p b)
  exact ⟨h.1, artinSchreier_irreducible (traceEntry_spec b), h.2⟩

def unityPoly (K : Type*) [Field K] (r : ℕ) : K[X] := ∑ j ∈ Finset.range r, X ^ j

omit [DecidableEq K] [Finite K] in
theorem unityPoly_degree {r : ℕ} (hr : r.Prime) :
    (unityPoly K r).natDegree + 1 = r := by
  have hm : (unityPoly K r).Monic := monic_geom_sum_X hr.ne_zero
  have he : unityPoly K r * (X - C 1) = X ^ r - C 1 := by
    rw [map_one]; exact geom_sum_mul _ _
  rw [← natDegree_X_sub_C (1 : K), ← natDegree_mul hm.ne_zero (monic_X_sub_C 1).ne_zero,
    he, natDegree_X_pow_sub_C]

omit [DecidableEq K] [Finite K] in
theorem unityPoly_nontrivial {r : ℕ} (hr : r.Prime) (hne : p ≠ r) :
    (unityPoly K r).eval 1 ≠ 0 := by
  let := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  rw [unityPoly, eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Ne, CharP.cast_eq_zero_iff K p]
  exact fun h => hne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).mp h)

def unityFactor (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) (r : ℕ) : K[X] :=
  (factor p v (unityPoly K r)).factors.headD 1

theorem unityFactor_spec (b : Basis (Fin e) (ZMod p) K) {r : ℕ} (hr : r.Prime) :
    let f := unityFactor p b r
    f.Monic ∧ Irreducible f ∧ f ∣ unityPoly K r ∧ f.natDegree < r := by
  have hm : (unityPoly K r).Monic := monic_geom_sum_X hr.ne_zero
  have hd := unityPoly_degree (K := K) hr
  have hp := hr.one_lt
  obtain ⟨he, hi, _⟩ := factor_valid b (unityPoly K r)
  unfold unityFactor
  cases h : (factor p b (unityPoly K r)).factors with
  | nil =>
    rw [h, List.prod_nil, mul_one] at he
    have hzero := (congrArg natDegree he.symm).trans (natDegree_C _)
    omega
  | cons f fs =>
    rw [h, List.prod_cons] at he
    obtain ⟨h₁,h₂⟩ := hi f (by rw [h]; exact List.mem_cons_self)
    have h₃ : f ∣ unityPoly K r := he ▸ dvd_mul_of_dvd_right (dvd_mul_right f fs.prod) _
    exact ⟨h₁, h₂, h₃, lt_of_le_of_lt (natDegree_le_of_dvd h₃ hm.ne_zero) (by omega)⟩

omit [DecidableEq K] [Finite K] in
theorem unityFactor_root {r : ℕ} (hr : r.Prime) (hne : p ≠ r)
    {f : K[X]} [Fact (Irreducible f)] (hd : f ∣ unityPoly K r) :
    AdjoinRoot.root f ^ r = 1 ∧ AdjoinRoot.root f ≠ 1 := by
  have hz := AdjoinRoot.mk_eq_zero.mpr hd
  constructor
  · have he : unityPoly K r * (X - 1) = X ^ r - 1 := geom_sum_mul _ _
    have h := congrArg (AdjoinRoot.mk f) he
    rw [map_mul, hz, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
    exact sub_eq_zero.mp h.symm
  · intro hu
    apply unityPoly_nontrivial (K := K) hr hne
    apply (algebraMap K (AdjoinRoot f)).injective
    rw [map_zero, unityPoly, eval_finsetSum, map_sum]
    rw [unityPoly, map_sum] at hz
    simpa only [eval_pow, eval_X, map_pow, AdjoinRoot.mk_X, hu, one_pow, map_one] using hz

omit [Finite K] [DecidableEq K] in
theorem unityFactor_order {r : ℕ} (hr : r.Prime) (hne : p ≠ r)
    {f : K[X]} [Fact (Irreducible f)] (hd : f ∣ unityPoly K r) :
    orderOf (asUnit (AdjoinRoot.root f)) = r := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨ha, hb⟩ := unityFactor_root hr hne hd
  have h0 : AdjoinRoot.root f ≠ 0 := fun h =>
    zero_ne_one ((zero_pow hr.ne_zero).symm.trans (h ▸ ha))
  rw [← orderOf_units, asUnit]
  simp only [h0, ↓reduceDIte, Units.val_mk0]
  exact orderOf_eq_prime ha hb


def adjoinBasis (b : Basis (Fin e) (ZMod p) K) {f : K[X]} (hf : f.Monic) :
    Basis (Fin (e * (AdjoinRoot.powerBasis' hf).dim)) (ZMod p) (AdjoinRoot f) :=
  (b.smulTower (AdjoinRoot.powerBasis' hf).basis).reindex finProdFinEquiv

omit [Finite K] [DecidableEq K] in
theorem adjoinBasis_dim {f : K[X]} (hf : f.Monic) :
    e * (AdjoinRoot.powerBasis' hf).dim = e * f.natDegree := by
  rw [AdjoinRoot.powerBasis'_dim]

def kummerPoly (b : Basis (Fin e) (ZMod p) K) {f : K[X]} [Fact (Irreducible f)]
    (hf : f.Monic) (r : ℕ) : (AdjoinRoot f)[X] :=
  X ^ r - C (extendUnit p (adjoinBasis b hf) (p ^ (e * f.natDegree) - 1) r
    (asUnit (AdjoinRoot.root f)) : AdjoinRoot f)

omit [DecidableEq K] in
theorem kummerPoly_spec (b : Basis (Fin e) (ZMod p) K) {r : ℕ} (hr : r.Prime) (hne : p ≠ r)
    {f : K[X]} [Fact (Irreducible f)] (hf : f.Monic) (hd : f ∣ unityPoly K r) :
    let g := kummerPoly b hf r
    g.Monic ∧ Irreducible g ∧ g.natDegree = r := by
  let := hf.finite_adjoinRoot
  let : Finite (AdjoinRoot f) := Module.finite_of_finite K
  have he : finrank (ZMod p) (AdjoinRoot f) = e * f.natDegree :=
    ((finrank_eq_card_basis (adjoinBasis b hf)).trans (Fintype.card_fin _)).trans
      (adjoinBasis_dim hf)
  have hN : p ^ (e * f.natDegree) - 1 = Nat.card (AdjoinRoot f)ˣ := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot f),
      Nat.card_zmod, he]
  have h := extendUnit_nonpower (adjoinBasis b hf) hN hr (unityFactor_order hr hne hd)
  exact ⟨monic_X_pow_sub_C _ hr.ne_zero, irreducible_X_pow_sub_C_of_prime hr h,
    natDegree_X_pow_sub_C _⟩

omit [DecidableEq K] in
theorem kummer_fixed {r : ℕ} (hr : r.Prime) {f : K[X]} [Fact (Irreducible f)] (hf : f.Monic)
    (hlt : f.natDegree < r) {g : (AdjoinRoot f)[X]} [Fact (Irreducible g)]
    (hg : g.Monic) (hd : g.natDegree = r) :
    finrank K (fixedField K (AdjoinRoot g) r) = r ∧
      finrank K (AdjoinRoot g) = f.natDegree * r ∧ finrank K (AdjoinRoot g) ≤ r^2 := by
  let := hf.finite_adjoinRoot
  let : Finite (AdjoinRoot f) := Module.finite_of_finite K
  let := hg.finite_adjoinRoot
  let : Finite (AdjoinRoot g) := Module.finite_of_finite (AdjoinRoot f)
  have he : finrank K (AdjoinRoot g) = f.natDegree * r := by
    rw [← finrank_mul_finrank K (AdjoinRoot f), (AdjoinRoot.powerBasis' hf).finrank,
      (AdjoinRoot.powerBasis' hg).finrank, AdjoinRoot.powerBasis'_dim,
      AdjoinRoot.powerBasis'_dim, hd]
  refine ⟨fixedField_finrank K (AdjoinRoot g) hr.ne_zero (he ▸ dvd_mul_left _ _), he, ?_⟩
  rw [he, pow_two]
  exact Nat.mul_le_mul_right _ hlt.le

end GI.FiniteAlgebra
