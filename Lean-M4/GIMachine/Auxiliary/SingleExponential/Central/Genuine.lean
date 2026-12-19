import GIMachine.Auxiliary.SingleExponential.Central.Source
import GITheory.Auxiliary.SingleExponential.Central.Genuine

/-!
# The genuine linear action on a numbered tensor basis

Choose the native basis for the original action and the computed
ordered basis for the reciprocal action.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Source

variable (s : Source)

abbrev partner := Matrices.partner s.q.ρ s.q.one s.representation

abbrev tensor := (Axes.fin s.q.x.m).product s.axes

abbrev genuine := Matrices.genuine s.q.x.basis s.q.ρ s.q.one s.representation

theorem genuine_eq (x : s.q.E) :
    s.genuine (s.q.D.p x) =
      Tensor.two (Rows.display s.q.x.basis (s.q.matrix x),s.representation.ρ x) :=
  Matrices.apply_lift _ _ _ _ x

theorem genuine_original (g : s.q.v.G) :
    s.genuine g =
      Tensor.two (Rows.display s.q.x.basis (rowUnit (s.q.ρ.act g)),s.partner.act g) :=
  Matrices.apply_original _ _ _ _ g

theorem tensor_bound : s.tensor.size ≤ s.q.x.m * (2 ^ s.q.v.n) ^ 498 :=
  Nat.mul_le_mul_left _ s.size

end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
