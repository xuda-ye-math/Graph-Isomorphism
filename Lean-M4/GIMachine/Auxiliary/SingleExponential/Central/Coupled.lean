import GIMachine.Auxiliary.SingleExponential.Central.Returns
import GIMachine.Auxiliary.SingleExponential.Central.Genuine
import GITheory.Auxiliary.SingleExponential.Central.Family

/-!
# Coupling the prescribed factor with its reciprocal action

Use the standard row basis at the origin. The product over the return
group is genuine, so the very same matrix labels every parallel copy
of a cut edge.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i : q.I)

abbrev firstAxis := Axes.fin (q.P.p i)
abbrev secondAxis := Axes.fin (q.P.d i)
abbrev context := view (q.localGroup i).subtype (q.localGroup i).subtype_injective

theorem context_action : (q.context i).act = (q.localGroup i).subtype := view_act _ _

abbrev input : Input where
  K := q.field i
  x := (q.secondAxis i).vectors (q.field i)
  positive := q.P.hd i
  v := q.context i
  ρ := (q.returns i).projective
  one := (q.returns i).normalized

abbrev source : Source where
  q := q.input i
  l := (q.cuts i).l
  top := (q.cuts i).top

abbrev T := (q.source i).representation.I
abbrev partner : Axes (q.T i) := (q.source i).axes
abbrev tensor := (q.secondAxis i).product (q.partner i)

theorem size : Nat.card (q.T i) ≤ 2 ^ (498 * Fintype.card (Fin q.v.n)) := by
  rw [← (q.partner i).size_eq]
  apply (q.source i).size.trans_eq
  rw [Fintype.card_fin,← pow_mul,mul_comm]
  rfl

theorem display (g : q.localGroup i) :
    Rows.display (q.input i).x.basis (rowUnit ((q.input i).ρ.act g)) =
      (q.returns i).matrix g := by
  change Rows.display ((Pi.basisFun (q.P.K i) (Fin (q.P.d i))).reindex (Equiv.refl _))
    (rowUnit ((q.returns i).projective.act g)) = _
  rw [Basis.reindex_refl]
  exact (q.returns i).display g

abbrev coupling :
    Coupling (q.marking i) (q.P.K i) (Fin (q.P.d i)) (q.T i) where
  n := (q.tensor i).size
  e := (q.tensor i).number
  d := (q.returns i).matrix
  t := (q.source i).partner.act
  m := (q.source i).genuine
  product g := ((q.source i).genuine_original g).trans
    (congrArg (fun A => Tensor.two (A,(q.source i).partner.act g)) (q.display i g))

abbrev Transitive := ∀ j, ∃ g, q.P.ρ.act i g = j

abbrev expansion (o : q.Transitive i) :=
  q.P.expansion i q.v.act q.v.faithful (q.packet i) (q.cuts i).atlas o

end Family
end GI.RAM.Auxiliary.SingleExponential.Lifts
