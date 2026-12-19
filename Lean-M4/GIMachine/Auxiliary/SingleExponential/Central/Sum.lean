import GIMachine.Auxiliary.SingleExponential.Central.Native
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Concatenating two ordered bases

The left block occupies the first coordinates. A single scalar is a
one-dimensional block and can be appended just like any other block.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

abbrev Ground.line (K : Ground) : Native K where
  V := K.F
  m := 1
  basis := Basis.singleton (Fin 1) K.F

theorem Ground.line_coord (K : Ground) (c : K.F) (i : Fin 1) :
    K.line.basis.repr c i = c := Basis.singleton_repr _ _ _ _

namespace Native

variable {K : Ground} (x y : Native K)

abbrev sum : Native K where
  V := x.V × y.V
  m := x.m + y.m
  basis := (x.basis.prod y.basis).reindex finSumFinEquiv

theorem sum_left (v : x.V × y.V) (i : Fin x.m) :
    (x.sum y).basis.repr v (i.castAdd y.m) = x.basis.repr v.1 i := by
  change ((x.basis.prod y.basis).reindex finSumFinEquiv).repr v _ = _
  rw [Basis.repr_reindex_apply,finSumFinEquiv_symm_apply_castAdd,Basis.prod_repr_inl]

theorem sum_right (v : x.V × y.V) (j : Fin y.m) :
    (x.sum y).basis.repr v (j.natAdd x.m) = y.basis.repr v.2 j := by
  change ((x.basis.prod y.basis).reindex finSumFinEquiv).repr v _ = _
  rw [Basis.repr_reindex_apply,finSumFinEquiv_symm_apply_natAdd,Basis.prod_repr_inr]

end Native

end GI.RAM.Auxiliary.SingleExponential.Lifts
