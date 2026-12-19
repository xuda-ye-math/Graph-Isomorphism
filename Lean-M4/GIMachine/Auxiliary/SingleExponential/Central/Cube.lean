import GIMachine.Auxiliary.SingleExponential.Central.Axes
import GITheory.Auxiliary.SingleExponential.Central.Exchange
import Mathlib.Data.Nat.Bitwise

/-!
# A binary address for a tensor of doubled subset spaces

A position consists of one block selector followed by one bit per
natural letter. Concatenating these strings gives all the tensor
coordinates, with no search for a basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central

abbrev Cube (m n : ℕ) := Fin m → Index (Fin n)

namespace Cube

variable {m n : ℕ}

def digits (d : ℕ) (x : Fin (2 ^ d)) : Fin d → Bool :=
  fun j => x.val.testBit j.val

theorem bijective (d : ℕ) : Function.Bijective (digits d) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < d
  · exact congrFun he ⟨k,h⟩
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
  rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hpow),
    Nat.testBit_eq_false_of_lt (y.isLt.trans_le hpow)]

def stretch (x : Cube m n) (k : Fin (m * (n+1))) : Bool :=
  Fin.cons (α := fun _ => Bool) (x k.divNat).2 (x k.divNat).1 k.modNat

theorem digit_at (x : Cube m n) (i : Fin m) (j : Fin (n+1)) :
    stretch x (finProdFinEquiv (i,j)) = Fin.cons (α := fun _ => Bool) (x i).2 (x i).1 j := by
  have e := finProdFinEquiv.symm_apply_apply (i,j)
  change ((finProdFinEquiv (i,j)).divNat,(finProdFinEquiv (i,j)).modNat) = (i,j) at e
  unfold stretch
  rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]

theorem covers (m n : ℕ) : Function.Bijective (stretch (m := m) (n := n)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Cube,Index,Clifford.Bits,mul_comm m,pow_mul,pow_succ]⟩
  intro x y he
  funext i
  apply Prod.ext
  · funext j
    simpa only [digit_at,Fin.cons_succ] using congrFun he (finProdFinEquiv (i,j.succ))
  simpa only [digit_at,Fin.cons_zero] using congrFun he (finProdFinEquiv (i,0))

def axes (m n : ℕ) : Axes (Cube m n) where
  size := 2 ^ (m * (n+1))
  number := (Equiv.ofBijective stretch (covers m n)).trans
    (Equiv.ofBijective _ (bijective _)).symm

theorem read (x : Cube m n) (i : Fin m) (j : Fin (n+1)) :
    ((axes m n).number x).val.testBit (finProdFinEquiv (i,j)).val =
      Fin.cons (α := fun _ => Bool) (x i).2 (x i).1 j := by
  let d := Equiv.ofBijective _ (bijective (m * (n+1)))
  exact (congrFun (d.apply_symm_apply (stretch x)) _).trans (digit_at x i j)

end Cube

end GI.RAM.Auxiliary.SingleExponential.Lifts
