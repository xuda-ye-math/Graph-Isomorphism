import GITheory.Group.Classification.Bridge.Exceptional.Perfect
import GITheory.Group.Classification.Root
import CFSG.Blueprint.Catalog
import Mathlib.Algebra.CharP.CharAndCard

/-!
# Rank-one maps in the two Ree families

The two root hypotheses concern the original fixed matrix groups. Neither
hypothesis assumes that the fixed group is perfect or centerless. Only the
source of the rank-one map has to be perfect, which follows from the field
size. The Tits parameter uses the ambient order bound and needs no rank-one map.
-/

namespace GI.Simple.ExceptionalBridge

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open _root_.CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

/-- `CFSG/Walter/Ree/Model/PSL2.lean` supplies `smallReePsi_mem` and
`smallReePsi_eq_one_iff`. The upper-right matrix entry excludes the trivial
map. `ReeTag.reeGamma_eq_reeFixedGroup` gives membership in this subgroup. -/
def SmallReeRoot : Prop :=
  ∀ (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K 3], 1 ≤ a →
    Nat.card K = 3 ^ (2*a+1) →
    ∃ ψ : SL(2,K) →* ModGL .G2 K,
      (∀ g, ψ g ∈ reeFixedGroup .G2 K reeG2Perm
        (fun i => if i ∈ reeG2Long then 3 ^ a else 3 ^ (a+1))) ∧ ψ ≠ 1

/-- `CFSG/LieType/Ree/LargeReeA1Pair.lean` supplies `largeReeA1Hom_range`
and `eq_one_of_largeReeA1Hom_eq_one`. The two root subgroups in the range
both lie in the same fixed group. -/
def LargeReeRoot : Prop :=
  ∀ (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K 2], 1 ≤ a →
    Nat.card K = 2 ^ (2*a+1) →
    ∃ ρ : SL(2,K) →* ModGL .F4 K,
      (∀ g, ρ g ∈ reeFixedGroup .F4 K reeF4Perm
        (fun i => if i ∈ reeF4Long then 2 ^ a else 2 ^ (a+1))) ∧ ρ ≠ 1

variable {T : Type} [Group T] {t : StatedLieTag} {p f b : ℕ}

/-- Compare the subgroup in its ambient realization before quotienting. -/
theorem derived_card_le {M : Type} [Group M] {A H : Subgroup M} (hA : 0 < Nat.card A)
    (hH : H ≤ A) (e : T ≃* DerivedCentralQuotient H) : Nat.card T ≤ Nat.card A := by
  let : Finite A := Nat.finite_of_card_ne_zero hA.ne'
  have hi := Subgroup.inclusion_injective (H.commutator_le_self.trans hH)
  let : Finite ↥⁅H, H⁆ := Finite.of_injective _ hi
  rw [Nat.card_congr e.toEquiv]
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
    (Nat.card_le_card_of_injective _ hi)

/-- The only ambient groups used here have types `G₂` and `F₄`.
The same implication works for either a dimension estimate or an order formula. -/
theorem reeTits_of_ambient
    (g2 : ∀ (K : Type) [Field K] [Finite K], 0 < Nat.card (adjointGroup .G2 K) ∧
      Nat.card (adjointGroup .G2 K) ≤ Nat.card K ^ b)
    (f4 : ∀ (K : Type) [Field K] [Finite K], 0 < Nat.card (adjointGroup .F4 K) ∧
      Nat.card (adjointGroup .F4 K) ≤ Nat.card K ^ b)
    (psi : SmallReeRoot) (rho : LargeReeRoot) (h : ReeTitsModel T t p f) :
    BoundedRoot.{0,0} T b := by
  cases t with
  | twistedG2 =>
    have hp : p = 3 := h.1.2.2.2.1
    subst p
    obtain ⟨hadm, a, hfa, hmodel⟩ := h
    have hf : 3 ≤ f := hadm.2.2.2.2.2
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 3 := charP_of_card_eq_prime_pow (f := f) (by
      rw [← Nat.card_eq_fintype_card, hK])
    have h4 : 4 ≤ 3 ^ f := (show 4 ≤ 3 ^ 3 by decide).trans
      (Nat.pow_le_pow_right (by decide) hf)
    obtain ⟨ψ, hm, hn⟩ := psi a K (by omega) (hK.trans (by rw [hfa]))
    obtain ⟨φ, hφ⟩ := linear_through_derived (h4.trans hK.ge) e ψ hm hn
    exact .of_linear φ hφ ((derived_card_le (g2 K).1 inf_le_left e).trans (g2 K).2)
  | twistedF4 =>
    have hp : p = 2 := h.1.2.2.2.1
    subst p
    obtain ⟨hadm, a, hfa, hmodel⟩ := h
    have hf : 3 ≤ f := hadm.2.2.2.2.2
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 2 := charP_of_card_eq_prime_pow (f := f) (by
      rw [← Nat.card_eq_fintype_card, hK])
    have h4 : 4 ≤ 2 ^ f := (show 4 ≤ 2 ^ 3 by decide).trans
      (Nat.pow_le_pow_right (by decide) hf)
    obtain ⟨ρ, hm, hn⟩ := rho a K (by omega) (hK.trans (by rw [hfa]))
    obtain ⟨φ, hφ⟩ := linear_through_derived (h4.trans hK.ge) e ρ hm hn
    exact .of_linear φ hφ ((derived_card_le (f4 K).1 inf_le_left e).trans (f4 K).2)
  | Tits =>
    have hp : p = 2 := h.1.2.2.2.1
    have hf : f = 1 := h.1.2.2.2.2
    obtain ⟨_, _, _, hmodel⟩ := h
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
    have ht := (derived_card_le (f4 K).1 inf_le_left e).trans (f4 K).2
    rw [hK, hp, hf, pow_one] at ht
    exact .of_small ht
  | _ =>
    obtain ⟨_, _, _, h⟩ := h
    exact h.elim

end GI.Simple.ExceptionalBridge
