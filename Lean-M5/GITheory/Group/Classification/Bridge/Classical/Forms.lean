import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Coordinate forms of the three orthogonal models

The minus model has one fewer hyperbolic pair than the plus model
and a binary tail. All three formulas are valid in characteristic
two, including the last square in odd dimension.
-/

namespace GI.Simple.ClassicalBridge

open QuadraticMap

noncomputable section

variable (n : ℕ) (K : Type) [Field K]

def plusForm : QuadraticForm K (Fin n ⊕ Fin n → K) :=
  ∑ i : Fin n, proj (.inl i) (.inr i)

def oddForm : QuadraticForm K (Fin n ⊕ Fin n ⊕ Unit → K) :=
  (∑ i : Fin n, proj (.inl i) (.inr (.inl i))) + proj (.inr (.inr ())) (.inr (.inr ()))

variable {K}

def minusForm (b c : K) : QuadraticForm K (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K) :=
  (∑ i : Fin (n-1), proj (.inl i) (.inr (.inl i))) +
    proj (.inr (.inr 0)) (.inr (.inr 0)) +
    b • proj (.inr (.inr 0)) (.inr (.inr 1)) +
    c • proj (.inr (.inr 1)) (.inr (.inr 1))

variable {n}

theorem plus_apply (v : Fin n ⊕ Fin n → K) :
    plusForm n K v = ∑ i, v (.inl i) * v (.inr i) :=
  sum_apply _ _ _

theorem odd_apply (v : Fin n ⊕ Fin n ⊕ Unit → K) :
    oddForm n K v = ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr ())) ^ 2 := by
  simp [oddForm,sum_apply,pow_two]

theorem minus_apply (b c : K) (v : Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K) :
    minusForm n b c v = ∑ i, v (.inl i) * v (.inr (.inl i)) +
      v (.inr (.inr 0)) ^ 2 + b * v (.inr (.inr 0)) * v (.inr (.inr 1)) +
      c * v (.inr (.inr 1)) ^ 2 := by
  simp [minusForm,sum_apply,pow_two,mul_assoc]

end

end GI.Simple.ClassicalBridge
