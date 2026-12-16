import GITheory.FPT.Classification
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.SolutionProjection
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Compatibility

/-!
# Transferring the projective identity to the evaluation cell

State the relation for an arbitrary projection before choosing a local
model. This makes the quotient and the ambient change of scalars explicit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open GI.Vector.Affine GI.Vector.Coordinates Module Mixed.EvaluationRAM
open scoped Classical
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace MixedMatrix

def Projects {F U W V : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] W) (q : W →ₗ[F] V) (T : End F U) (B : V ≃ₗ[F] V) : Prop :=
  ∃ c : Fˣ, ∀ v, q (e (T v)) = (c : F) • B (q (e v))

theorem transfer {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [Nontrivial N.V]
    (main : GI.CFSG.Factors) (r : Fin C.lineRows.length)
    (w : C.independentAmbient main r) (T : End (ZMod p) N.V)
    (h : C.independentEquations (C.independentRoute main r w) T) (hn : T ≠ 0) :
    Projects N.fourthExtension (C.indexedFamily.q (C.solverLabel r))
      (fourth N.powerBase.K (h.equiv hn)).toLinearMap
      ((C.localBasisModel main r).onWreath w) :=
  C.independent_solution_projection main r w T h hn

theorem projective {p d ℓ k : ℕ} [Fact p.Prime] {P : Type}
    [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : GI.Vector.Affine.Frame.Coordinate.Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [Algebra (ZMod p) F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ)
    (e : Basis (Fin k) (ZMod p) F) (h : 0 < ℓ)
    (u : ∀ j, (D.formal.localList j).Nodup) (y : N.VectorPair)
    {U W : Type} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (f : U ≃ₗ[F] W) (q : W →ₗ[F] V) (T : End F U)
    (j : Fin (ofModel D e h u y).D.ambient.length)
    (proj : Projects f q T (D.onWreath ((ofModel D e h u y).D.ambient.get j))) :
    ∃ B : MixedMatrix.Iso (ofModel D e h u y), (∀ v, q (f (T v)) = B (q (f v))) ∧
      Correct (ofModel D e h u y) j B :=
  witness (ofModel D e h u y) (fun v => q (f v)) T j proj

end MixedMatrix

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)
    (j : z.Index r)

theorem agrees_fourth : z.Agrees r j (z.fourthAt r j) := by
  have hg := MixedMatrix.transfer z.C z.main r ((z.evalCell r).D.ambient.get j)
    (z.C.independentMatrix (z.routeAt r j)) (z.C.independentMatrix_solves (z.routeAt r j))
    (z.C.independentMatrix_nonzero (z.routeAt r j))
  exact MixedMatrix.projective (z.C.localBasisModel z.main r) z.C.scalarBasis
    z.width_positive (z.unique r) z.y z.M.fourthExtension
    (z.C.indexedFamily.q (z.C.solverLabel r)) (z.fourthAt r j) j hg

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
