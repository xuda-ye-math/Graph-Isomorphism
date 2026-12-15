import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Over

/-!
# Fourth-power contracts

These statements expand the pure tensor, compare the full commutant
with any working extension, and test the result on a family of jointly
injective coordinates. They impose no restriction on characteristic.
-/

namespace GI.Verification.FourthPowerAudit

open Module TensorProduct GI.Vector.Affine GI.Vector.Affine.Frame

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem common_form {x y : V}
    (h : (x ⊗ₜ[K] x) ⊗ₜ[K] (x ⊗ₜ[K] x) = (y ⊗ₜ[K] y) ⊗ₜ[K] (y ⊗ₜ[K] y)) :
    (∀ f : V →ₗ[K] K, f x ^ 3 • x = f y ^ 3 • y) ∧
      ∃ c : K, c ^ 4 = 1 ∧ x = c • y :=
  ⟨FourthPower.contract_eq h,(FourthPower.tensor_eq_iff x y).mp h⟩

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)

theorem descent (hs : N.action.Simple) (hn : 0 < N.dimension) (x y : N.V) :
    let E := N.action.intertwiners ⊤
    let _ := (N.commutant_field hs hn).toField
    ∀ (D : Type*) [Field D] [Algebra E D],
      let u := (1 : D) ⊗ₜ[E] x
      let v := (1 : D) ⊗ₜ[E] y
      ((u ⊗ₜ[D] u) ⊗ₜ[D] (u ⊗ₜ[D] u) = (v ⊗ₜ[D] v) ⊗ₜ[D] (v ⊗ₜ[D] v)) ↔
        N.power x = N.power y := by
  intro E _ D _ _
  exact (FourthPower.extended_scalar_iff E D x y).trans
    (N.power_commutant_iff (N.commutant_field hs hn) x y).symm

theorem residual (x y : N.V) (h : N.power x = N.power y) :
    (∀ a : N.action.operators, a.val x = 0 ↔ a.val y = 0) ∧
      ∀ g : N.G, N.power (N.action.act g x) = N.power (N.action.act g y) := by
  refine ⟨fun a => ?_,fun g => N.power_act g h⟩
  rw [← N.action.mem_annihilator,← N.action.mem_annihilator,N.power_annihilator h]

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

theorem coordinates (D : Type*) [Field D] [Algebra N.powerBase.K D]
    (he : IsField (N.action.intertwiners ⊤)) {ι : Type*} {W : ι → Type*}
    (π : ∀ i, N.ExtendedFourth D → W i) (inj : ∀ z t, (∀ i, π i z = π i t) → z = t)
    (x y : N.V) (g : N.G) :
    (∀ i, π i ((N.actionOver D).act g (N.powerOver D x)) = π i (N.powerOver D y)) ↔
      ∃ c : N.action.intertwiners ⊤, c^4 = 1 ∧ N.action.act g x = c.val y := by
  have hs : Function.Injective (fun z i => π i z) := fun z t e => inj z t (congrFun e)
  simp only [N.actionOver_power]
  exact (N.powerOver_separates D π hs _ _).trans (N.power_commutant_iff he _ _)

#print axioms FourthPower.contract_tensor
#print axioms FourthPower.tensor_eq_zero_iff
#print axioms FourthPower.tensor_eq_iff
#print axioms FourthPower.extend_injective
#print axioms FourthPower.extended_scalar_iff
#print axioms FourthPower.natural
#print axioms Frame.powerBase_simple
#print axioms Frame.power_commutant_iff
#print axioms Frame.fourthAction_power
#print axioms Frame.power_act
#print axioms Frame.power_annihilator
#print axioms Frame.fourth_dimension_simple
#print axioms Frame.powerOver_dimension
#print axioms Frame.actionOver_extend
#print axioms Frame.powerOver_annihilator
#print axioms Frame.powerOver_separates
#print axioms common_form
#print axioms descent
#print axioms residual
#print axioms coordinates

end GI.Verification.FourthPowerAudit
