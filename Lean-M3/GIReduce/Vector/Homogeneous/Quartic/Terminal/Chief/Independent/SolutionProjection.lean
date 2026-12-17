import GITheory.FPT.Classification
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Projection
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Realize
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain

/-!
# The actual prime-field solution induces the displayed projective action

The first scalar comes from uniqueness in the ambient representation.
After taking fourth powers it becomes its fourth power. The second scalar
comes from changing the trivializations of the moving factors.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    [Nontrivial N.V] (main : GI.CFSG.Factors) (r : Fin C.lineRows.length)

open SlotOrbit.Full
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable (w : C.independentAmbient main r)

private theorem project_scale {U V W F : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (A B : U ≃ₗ[F] U) (e : FourthPower.Space F U ≃ₗ[F] V)
    (q : V →ₗ[F] W) (t : W ≃ₗ[F] W)
    (he : ∃ a : Fˣ, ∀ v, A v = (a : F) • B v)
    (hq : ∃ c : Fˣ, ∀ z, q (e (fourth F B z)) = (c : F) • t (q (e z))) :
    ∃ c : Fˣ, ∀ z, q (e (fourth F A z)) = (c : F) • t (q (e z)) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨c,hc⟩ := hq
  refine ⟨a ^ 4 * c,fun z => ?_⟩
  rw [Normalized.fourth_scale A B a ha z, map_smul, map_smul, hc, Units.val_mul, mul_smul]

theorem independent_solution_projection (T : End (ZMod p) N.V)
    (h : C.independentEquations (C.independentRoute main r w) T) (hn : T ≠ 0) :
    ∃ c : N.powerBase.Kˣ, ∀ z : N.Fourth,
      C.indexedFamily.q (C.solverLabel r) (N.fourthExtension
        (fourth N.powerBase.K (h.equiv hn) z)) =
      (c : N.powerBase.K) • (C.localBasisModel main r).onWreath w
        (C.indexedFamily.q (C.solverLabel r) (N.fourthExtension z)) :=
  project_scale (h.equiv hn) (C.independentLift (C.independentRoute main r w)) N.fourthExtension
    (C.indexedFamily.q (C.solverLabel r)) ((C.localBasisModel main r).onWreath w)
    (C.independent_proportional _ T hn h) (C.independent_projection main r w)

end GI.Vector.Affine.Frame.Chief
