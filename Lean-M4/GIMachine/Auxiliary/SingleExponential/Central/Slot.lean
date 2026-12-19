import GIMachine.Auxiliary.SingleExponential.Central.Components
import GITheory.Auxiliary.SingleExponential.Central.Placed

/-!
# Embedding a matrix at a numbered position

Use the enumeration of the abstract tensor product when forming the
matrix, and the physical interval of the orbit when comparing positions.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central Lifts
open scoped GI.Auxiliary.SingleExponential.Central.Layer

variable {F : Type} [Field F]

private abbrev localize {A : Type} [Group A] (L : Layer A) (i : L.I) :=
  Tensor.slot (J := Index (Fin L.n)) (F := F) i

private theorem at_position {A : Type} [Group A] (L : Layer A) (i : L.I)
    (B : GL (Index (Fin L.n)) F) (x y : L.Basis) :
    localize L i B x y = if ∀ j, j ≠ i → x j = y j then B (x i) (y i) else 0 :=
  Tensor.embedded i B x y

namespace Seed

variable (u : Seed)

def localMatrix (i : u.Index) : GL (Central.Index (Fin u.n)) F →* GL u.Basis F :=
  localize u.layer i

theorem entry (i : u.Index) (B : GL (Central.Index (Fin u.n)) F) (x y : u.layer.Basis) :
    u.localMatrix i B x y =
      if ∀ j : u.Index, j ≠ i → x j = y j then B (x i) (y i) else 0 := by
  apply (at_position u.layer i B x y).trans
  by_cases h : ∀ j : u.Index, j ≠ i → x j = y j
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  exact (ite_eq_right h).trans (ite_eq_right h).symm

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
