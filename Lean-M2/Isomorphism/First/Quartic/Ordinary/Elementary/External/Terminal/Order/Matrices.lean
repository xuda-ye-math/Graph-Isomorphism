import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Feed

/-!
# Measuring a lift in the ordered quotient basis

An operator on the fourth power is given in the ambient basis. The
section of the projected columns sends each quotient basis vector
back to a known ambient column. Projecting its image computes one
column of the operator on the quotient. The outer index is the input
column throughout.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

abbrev Operator := Module.End z.M.powerBase.K z.M.Fourth
abbrev LinearAt := (z.evalCell r).V ≃ₗ[(z.evalCell r).F] (z.evalCell r).V
abbrev splitAt := z.C.columns (z.C.solverLabel r)

def Induces (T : z.Operator) (A : z.LinearAt r) : Prop :=
  ∀ y, (z.splitAt r).q (T y) = A ((z.splitAt r).q y)

set_option maxHeartbeats 800000 in
theorem matrix_entry {T : z.Operator} {A : z.LinearAt r} (h : z.Induces r T A)
    (a b : Fin (z.splitAt r).size) :
    Elimination.row (GI.FiniteAlgebra.Coordinates.fromBasis z.C.scalarBasis).tests
      ((z.splitAt r).quotientBasis.repr
        ((z.splitAt r).q (T ((z.splitAt r).inc ((z.splitAt r).quotientBasis b)))) a) =
      (z.evalCell r).matrix A a b := by
  let y := (z.splitAt r).quotientBasis b
  have hy := (h ((z.splitAt r).inc y)).trans (congrArg A ((z.splitAt r).same y))
  exact congrArg (fun v =>
    Elimination.row (GI.FiniteAlgebra.Coordinates.fromBasis z.C.scalarBasis).tests
      ((z.splitAt r).quotientBasis.repr v a)) hy

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val))

include w hr

theorem Shown.matrices (T : ∀ i, (z i).Operator)
    (ht : Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis (T i)))
    (A : ∀ i, (z i).LinearAt (r i)) (ha : ∀ i, (z i).Induces (r i) (T i) (A i)) :
    Matrices Γ (fun i => (z i).evalCell (r i)) A := by
  let l := fun i => ((z i).splitAt (r i)).size
  let m := fun a : Σ i, Fin (l i) => l a.1
  have h := ((w.layers.liftFin l).liftFin m).compressedCoordinate
    (r := fun x => r x.1.1) ((hr.liftFin l).liftFin m)
    (T := fun x => T x.1.1) ((ht.liftFin l).liftFin m)
    (a := Sigma.snd) (b := fun x => x.1.2) (Num.finIndex _ _) ((Num.finIndex Γ l).liftFin m)
  apply Word.congr h
  exact fun x => (z x.1.1).matrix_entry (r x.1.1) (ha x.1.1) x.2 x.1.2

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
