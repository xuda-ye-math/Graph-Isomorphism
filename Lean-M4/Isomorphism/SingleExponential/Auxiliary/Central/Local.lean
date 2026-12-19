import Isomorphism.SingleExponential.Auxiliary.Central.Node

/-!
# Constructing the normalized local matrices

All choices of scalar representative give the same commutator.
The product-square of the first two such matrices yields the common
defect, tested at the first basis vector.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open scoped commutatorElement

namespace Node

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

namespace Branch

variable {b : α → Branch} (h : Ready Γ (fun i => (b i).p))
include h

variable (j : ∀ i, (b i).u.Index) (hj : Num Γ (fun i => (j i).val))
include hj

theorem liftedMatrix (g : ∀ i, (b i).L.T) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Word Γ (fun i => (b i).p.q.x.op ((b i).p.q.matrix ((b i).lifted (j i) (g i)))) :=
  h.original _ ((layer h).embed j hj g hg)

theorem normalizedMatrix (t : ∀ i, (b i).L.Points) (ht : Num Γ (fun i => (t i).val.val)) :
    Word Γ (fun i => (b i).p.q.x.op ((b i).p.q.matrix (((b i).factor (j i)).x (t i)))) := by
  let d := fun i => ((b i).spare (t i)).double (b i).L.distinct
  let c := fun i => cycle (b i).L.distinct (t i)
  let r := fun i => (b i).p.q.matrix ((b i).lifted (j i) (d i))
  let s := fun i => (b i).p.q.matrix ((b i).lifted (j i) (c i))
  have hr := liftedMatrix h j hj d (doubleTable h t ht)
  have hs := liftedMatrix h j hj c (cycleTable h t ht)
  have a := h.input.space
  apply (a.opMul _ _ (a.opMul _ _ (a.opMul r s hr hs) (a.opInv r hr)) (a.opInv s hs)).congr
  intro i
  rw [← (b i).normalized,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]

theorem defectMatrix :
    Word Γ (fun i => (b i).p.q.x.op ((b i).p.q.matrix ((b i).factor (j i)).defect.val)) := by
  let x := fun i => ((b i).factor (j i)).x ((b i).fixed 0 (by decide))
  let y := fun i => ((b i).factor (j i)).x ((b i).fixed 1 (by decide))
  have hx := normalizedMatrix h j hj (fun i => (b i).fixed 0 (by decide)) (Num.const _ 2)
  have hy := normalizedMatrix h j hj (fun i => (b i).fixed 1 (by decide)) (Num.const _ 3)
  have a := h.input.space
  have z := a.opMul (fun i => (b i).p.q.matrix (x i)) (fun i => (b i).p.q.matrix (y i)) hx hy
  apply (a.opMul _ _ z z).congr
  intro i
  rw [← (b i).defect,pow_two,map_mul,map_mul]

theorem sign : Num Γ (fun i => bit (((b i).factor (j i)).sign = 1)) := by
  let z := fun i => ((b i).factor (j i)).defect
  have f := Input.factor_word (q := fun i => (b i).p.q) h.input.native
    (fun i => (z i).val) (defectMatrix h j hj)
  have a := h.input.native.field
  apply (Nonunit.is_zero (fun i => Coordinates.fromBasis (b i).p.q.K.e)
    (fun i => ((b i).p.q.factor (z i).val).val - 1)
    (sub_row a.prime f a.one)).congr
  exact fun i => congrArg bit (propext ((b i).p.q.kernel_test _))

theorem doubled (t : ∀ i, (b i).L.Points) (ht : Num Γ (fun i => (t i).val.val)) :
    Word Γ (fun i => (b i).u.axes.encode (b i).p.q.K
      ((b i).u.localMatrix (j i) (((b i).factor (j i)).doubled (t i)))) :=
  (layer h).localMatrix (axes h) j hj t ht (fun i => ((b i).factor (j i)).sign)
    (fun i => ((b i).factor (j i)).sign_square) (sign h j hj)

end Branch
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
