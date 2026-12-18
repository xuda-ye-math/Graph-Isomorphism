import GITheory.Group.Height.Outer.Geck.Mixed.Relations

/-!
# Checks for the mixed Geck relations

The coefficient test starts with four roots given by their vectors.
The matrix tests include both equal and unequal labels and change
coefficients to any commutative ring.
-/

namespace GI.Verification.GeckMixedAudit

open RootPairing RootPairing.GeckConstruction GI.Geck.Bruhat.Mixed
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
  {i j : b.support}

theorem rectangle (hij : i ≠ j) (k l m n : ι)
    (hl : P.root l = P.root k + P.root i) (hm : P.root m = P.root k - P.root j)
    (hn : P.root n = P.root l - P.root j) :
    (∀ x, P.pairingIn ℤ x i ≠ 3) ∧
    (P.chainTopCoeff j k + 1) * (P.chainBotCoeff i m + 1) =
      (P.chainBotCoeff i k + 1) * (P.chainTopCoeff j l + 1) := by
  have hne : (i : ι) ≠ j := fun he => hij (Subtype.ext he)
  refine ⟨no_three i.property j.property hne hl hm (n := n) ?_,?_⟩
  · rw [hn,hl,hm]
    abel
  · rw [mul_comm,mul_comm (P.chainBotCoeff i k + 1)]
    exact diamond i.property j.property hne hl.symm hm.symm ⟨n,by rw [hn,hl]⟩

theorem relation [DecidableEq ι] (i j : b.support) :
    ⁅e i,f j⁆ = if i = j then h i else 0 := by
  split
  · subst j
    exact lie_e_f_same i
  · exact GI.Geck.Bruhat.lie_e_f_ne ‹i ≠ j›

theorem powers (R : Type*) [CommRing R] [DecidableEq ι] (hij : i ≠ j) (a c : ℕ) :
    Commute ((e i).map (Int.castRingHom R) ^ a)
      ((f j).map (Int.castRingHom R) ^ c) := by
  have h : Commute (e i) (f j) := commute_iff_lie_eq.mpr (GI.Geck.Bruhat.lie_e_f_ne hij)
  exact (h.map (Int.castRingHom R).mapMatrix).pow_pow a c

theorem sums (R : Type*) [CommRing R] [DecidableEq ι] (hij : i ≠ j)
    (s t : Finset ℕ) (a c : ℕ → R) :
    Commute (∑ n ∈ s, a n • (e i).map (Int.castRingHom R) ^ n)
      (∑ m ∈ t, c m • (f j).map (Int.castRingHom R) ^ m) := by
  apply Commute.sum_left
  intro n _
  apply Commute.sum_right
  intro m _
  exact ((powers R hij n m).smul_left (a n)).smul_right (c m)

#print axioms rectangle
#print axioms relation
#print axioms powers
#print axioms sums
#print axioms short_values
#print axioms odd_pairing
#print axioms no_three
#print axioms equal_pairing
#print axioms diamond
#print axioms cartan_column
#print axioms opposite_column
#print axioms ordinary_column
#print axioms GI.Geck.Bruhat.lie_e_f_ne

end GI.Verification.GeckMixedAudit
