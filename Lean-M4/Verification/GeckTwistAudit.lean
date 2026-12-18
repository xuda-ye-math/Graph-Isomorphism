import GITheory.Group.Height.Outer.Geck.Weyl.TwistCharacter
import GITheory.Group.Height.Outer.Geck.Weyl.TwistGroup
import GITheory.Group.Height.Outer.Geck.Weyl.TwistPower
import GITheory.Group.Height.Outer.Geck.Weyl.FixedGroup

/-!
# Checks of diagram-field twists in the Geck representation

Test the field-linear change of frame on arbitrary coefficients and
the criterion for a root element to belong to the fixed subgroup.
-/

namespace GI.Verify.GeckTwist

open RootPairing GI.Geck GI.Geck.Bruhat
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

theorem linear_readout (C E : Frame b K j) (a : K) :
    E.read (C.element a) = E.read (C.element 1) * a := by
  rw [C.change_element E a,E.read_element]

variable [Finite K] (D : Diagram b) (τ : RingAut K)

theorem fixed_element (hj : D.root j = j) (a : K) :
    (frame b K j).element a ∈ fixedGroup D τ ↔ twistFactor D τ j * τ a = a := by
  rw [mem_fixedGroup_iff D τ ((frame b K j).element_mem a),twist_factor,hj,
    Subtype.mk.injEq,(frame b K j).element_injective.eq_iff]

theorem fixed_readout (C : Frame b K j) {g : Rep b K} (hg : g ∈ fixedGroup D τ) :
    (C.twisted D τ).read g = τ (C.read g) := by
  obtain ⟨h,he⟩ := (mem_fixedGroup D τ g).mp hg
  have hr := twist_read D τ C ⟨g,h⟩
  rw [he] at hr
  exact hr

#print axioms linear_readout
#print axioms fixed_element
#print axioms fixed_readout
#print axioms Frame.change_zero
#print axioms Frame.change_element
#print axioms Frame.change_ne
#print axioms Frame.change_scalar
#print axioms twist_weyl
#print axioms twist_torus
#print axioms twist_monomial
#print axioms twist_weylPerm
#print axioms twist_diagonal
#print axioms twist_matrix
#print axioms twist_simpleElement
#print axioms twist_frame
#print axioms twist_element_to
#print axioms twist_element
#print axioms twist_root_to
#print axioms twist_root
#print axioms twist_diagonalCharacter
#print axioms twist_rootCharacter
#print axioms fixed_rootCharacter
#print axioms twist_read
#print axioms twist_map_monomial
#print axioms twist_map_diagonal
#print axioms twist_family
#print axioms twist_pos
#print axioms twist_U
#print axioms twist_opposite
#print axioms twist_period
#print axioms twistFactorPower_ne
#print axioms twist_factor
#print axioms twist_factor_power
#print axioms twist_factor_period
#print axioms mem_fixedGroup
#print axioms fixedGroup_le
#print axioms fixedGroupEquiv
#print axioms fixedGroupEquiv_val

end GI.Verify.GeckTwist
