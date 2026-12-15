import GIReduce.Algebra.Finite.PrimeExtension
import GIReduce.Algebra.Finite.Projection

/-!
# Constructing the requested extension by successive prime steps

The output includes a relative basis, so the next step can work with a
multiplication table. The list records dimensions of intermediate fields
and upper dimensions of polynomial quotients, relative to the original
base. Converting an abstract basis into table coordinates is a separate
linear-algebra operation.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

universe u

structure BuiltExtension (K : Type u) [Field K] (m : ℕ) where
  L : Type u
  [field : Field L]
  [over : Algebra K L]
  basis : Basis (Fin m) K L
  sizes : List ℕ
  bounded : ∀ n ∈ sizes, n ≤ m ^ 2

attribute [instance] BuiltExtension.field BuiltExtension.over

namespace BuiltExtension

variable {K : Type u} [Field K] {m n : ℕ}

theorem degree (x : BuiltExtension K m) : finrank K x.L = m :=
  (finrank_eq_card_basis x.basis).trans (Fintype.card_fin _)

instance finite [Finite K] (x : BuiltExtension K m) : Finite x.L :=
  Finite.of_injective x.basis.equivFun x.basis.equivFun.injective

instance decEq [DecidableEq K] (x : BuiltExtension K m) : DecidableEq x.L :=
  x.basis.equivFun.injective.decidableEq

def trivial (K : Type u) [Field K] : BuiltExtension K 1 where
  L := K
  basis := Basis.singleton (Fin 1) K
  sizes := [1]
  bounded := by simp

def compose (x : BuiltExtension K m) (y : BuiltExtension x.L n)
    (hm : 0 < m) (hn : 0 < n) : BuiltExtension K (m*n) := by
  let : Algebra K y.L := ((algebraMap x.L y.L).comp (algebraMap K x.L)).toAlgebra
  let : IsScalarTower K x.L y.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine { L := y.L
           basis := (x.basis.smulTower y.basis).reindex finProdFinEquiv
           sizes := x.sizes ++ y.sizes.map (m * ·)
           bounded := ?_ }
  intro a ha
  rw [mul_pow]
  rcases List.mem_append.mp ha with h | h
  · exact (x.bounded _ h).trans (Nat.le_mul_of_pos_right _ (pow_pos hn _))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact Nat.mul_le_mul (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm) (y.bounded _ hb)

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {e : ℕ}

def primeBasis (x : BuiltExtension K m) (b : Basis (Fin e) (ZMod p) K)
    [Algebra (ZMod p) x.L] [IsScalarTower (ZMod p) K x.L] :
    Basis (Fin (e*m)) (ZMod p) x.L :=
  (b.smulTower x.basis).reindex finProdFinEquiv

theorem prime_bound (x : BuiltExtension K m) (b : Basis (Fin e) (ZMod p) K) :
    ∀ a ∈ x.sizes, finrank (ZMod p) K * a ≤ e * m ^ 2 := by
  rw [(finrank_eq_card_basis b).trans (Fintype.card_fin _)]
  exact fun a ha => Nat.mul_le_mul_left _ (x.bounded a ha)

def fromMonic {f : K[X]} [Fact (Irreducible f)] (hf : f.Monic)
    (hd : f.natDegree = m) (hm : 0 < m) : BuiltExtension K m where
  L := AdjoinRoot f
  basis := (AdjoinRoot.powerBasis' hf).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim hf).trans hd))
  sizes := [m]
  bounded := by
    intro a ha
    rw [List.mem_singleton.mp ha, pow_two]
    exact Nat.le_mul_of_pos_right _ hm

variable [Finite K]

def fromKummer {r : ℕ} (hr : r.Prime) {f : K[X]} [Fact (Irreducible f)] (hf : f.Monic)
    (hlt : f.natDegree < r) {g : (AdjoinRoot f)[X]} [Fact (Irreducible g)]
    (hg : g.Monic) (hd : g.natDegree = r) : BuiltExtension K r := by
  let := hf.finite_adjoinRoot
  let : Finite (AdjoinRoot f) := Module.finite_of_finite K
  let := hg.finite_adjoinRoot
  let : Finite (AdjoinRoot g) := Module.finite_of_finite (AdjoinRoot f)
  let S := fixedField K (AdjoinRoot g) r
  have h := kummer_fixed hr hf hlt hg hd
  have ht : finrank S (AdjoinRoot g) = f.natDegree := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [mul_comm r f.natDegree, ← h.2.1, ← finrank_mul_finrank K S]
    exact congrArg (· * finrank S (AdjoinRoot g)) h.1.symm
  let b := ((AdjoinRoot.powerBasis' hf).basis.smulTower
    (AdjoinRoot.powerBasis' hg).basis).reindex finProdFinEquiv
  let pb := primeSubfieldBasis S hr h.1 ht b
  refine { L := S
           basis := pb.basis.reindex (finCongr (pb.finrank.symm.trans h.1))
           sizes := [f.natDegree, f.natDegree * r, r]
           bounded := ?_ }
  intro a ha
  have hrr : r ≤ r^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hr.pos
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hlt.le.trans hrr
  · exact h.2.1 ▸ h.2.2
  · exact hrr

variable [DecidableEq K]

def primeStep (b : Basis (Fin e) (ZMod p) K) {r : ℕ} (hr : r.Prime) :
    BuiltExtension K r := by
  by_cases he : p = r
  · subst r
    have h := characteristicStep b
    let : Fact (Irreducible (artinSchreier p (traceEntry p b))) := ⟨h.2.1⟩
    exact fromMonic h.1 h.2.2 hr.pos
  · let f := unityFactor p b r
    have h := unityFactor_spec b hr
    let : Fact (Irreducible f) := ⟨h.2.1⟩
    have hk := kummerPoly_spec b hr he h.1 h.2.2.1
    let : Fact (Irreducible (kummerPoly b h.1 r)) := ⟨hk.2.1⟩
    exact fromKummer hr h.1 h.2.2.2 hk.1 hk.2.2

/-- The degree is factored by trial division. A successive prime step is
fed the basis that was constructed at the previous one. -/
def build {K : Type u} [Field K] [Finite K] [DecidableEq K] [Algebra (ZMod p) K]
    {e : ℕ} (b : Basis (Fin e) (ZMod p) K) (m : ℕ) (hm : m ≠ 0) : BuiltExtension K m := by
  by_cases ht : m = 1
  · exact ht ▸ trivial K
  · have hp := Nat.minFac_prime ht
    have hn := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.minFac_dvd m)) hp.pos
    let x := primeStep b hp
    let : Algebra (ZMod p) x.L := ((algebraMap K x.L).comp (algebraMap (ZMod p) K)).toAlgebra
    let : IsScalarTower (ZMod p) K x.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let y := build (x.primeBasis b) (m / m.minFac) hn.ne'
    exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)) ▸ x.compose y hp.pos hn
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt

theorem build_spec (b : Basis (Fin e) (ZMod p) K) (m : ℕ) (hm : m ≠ 0) :
    let x := build b m hm
    finrank K x.L = m ∧ Nat.card x.L = p ^ (e*m) ∧
      ∀ a ∈ x.sizes, finrank (ZMod p) K * a ≤ e * m ^ 2 := by
  let x := build b m hm
  refine ⟨x.degree, ?_, x.prime_bound b⟩
  let : Module.Finite K x.L := Module.Finite.of_basis x.basis
  change Nat.card x.L = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := x.L), x.degree,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := K), Nat.card_zmod,
    (finrank_eq_card_basis b).trans (Fintype.card_fin _), pow_mul]

end BuiltExtension
end GI.FiniteAlgebra
