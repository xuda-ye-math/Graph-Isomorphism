import GIReduce.Algebra.Finite.UnitTest
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A unit on one tensor factor

Specialize the two-copy comparison to a unital subalgebra C of End(X)
acting by b ⊗ 1 on X ⊗ W. The procedure handles zero-dimensional spaces
and redundant rows, and the witness is returned in C itself.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module TensorProduct

variable {F X W : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup W] [Module F W]
  {C : Subalgebra F (End F X)} {k n m r : ℕ} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F X) (c : Basis (Fin m) F W)
  (a : Basis (Fin r) F C) (rs ts : List (X ⊗[F] W))

def tensorAction (C : Subalgebra F (End F X)) (W : Type*) [AddCommGroup W] [Module F W] :
    C →ₐ[F] End F (X ⊗[F] W) :=
  (End.rTensorAlgHom F X W).comp C.val

theorem tensorAction_apply (u : C) (x : X) (w : W) :
    tensorAction C W u (x ⊗ₜ[F] w) = u.val x ⊗ₜ[F] w :=
  LinearMap.rTensor_tmul _ _ _ _

def tensorCoordinates : Coordinates F (X ⊗[F] W) :=
  Coordinates.fromBasis ((b.tensorProduct c).reindex finProdFinEquiv)

theorem tensorCoordinates_lengths : (tensorCoordinates b c).gens.length = n*m ∧
    (tensorCoordinates b c).tests.length = n*m := by
  simp [tensorCoordinates, Coordinates.fromBasis]

include b a in
theorem tensor_algebra_dimension : r ≤ n*n := by
  let : Module.Finite F X := Module.Finite.of_basis b
  have h : finrank F C ≤ finrank F (End F X) := C.toSubmodule.finrank_le
  rw [finrank_eq_card_basis a, Fintype.card_fin, finrank_linearMap, finrank_eq_card_basis b,
    Fintype.card_fin] at h
  exact h

variable [DecidableEq F]

def tensorUnit : Option C :=
  TwoCopies.unitTest a (tensorAction C W) (tensorCoordinates b c) rs ts d

theorem tensorUnit_correct :
    match tensorUnit d b c a rs ts with
    | none => ¬∃ u : Cˣ, (rowSpan F rs).map (LinearMap.rTensor W u.val.val) = rowSpan F ts
    | some x => IsUnit x ∧ (rowSpan F rs).map (LinearMap.rTensor W x.val) = rowSpan F ts := by
  cases hx : tensorUnit d b c a rs ts with
  | none =>
    have h := TwoCopies.unitTest_iff a (tensorAction C W) (tensorCoordinates b c) rs ts d
    rw [tensorUnit] at hx
    rw [hx] at h
    exact fun he => False.elim (Bool.false_ne_true (h.mpr he))
  | some x =>
    exact TwoCopies.unitTest_some a (tensorAction C W) (tensorCoordinates b c) rs ts d hx

include a in
theorem tensorUnit_sizes :
    (TwoCopies.tests (tensorAction C W) (tensorCoordinates b c) rs ts).length =
      2*(rs.length+ts.length)*(n*m) ∧
    finrank F (TwoCopies.pairAlgebra (tensorAction C W) rs ts) ≤ 4*(n*n) := by
  refine ⟨by rw [TwoCopies.tests_length, (tensorCoordinates_lengths b c).2], ?_⟩
  exact (TwoCopies.dimension a _ (tensorCoordinates b c) rs ts).trans
    (Nat.mul_le_mul_left _ (tensor_algebra_dimension b a))

end GI.FiniteAlgebra
