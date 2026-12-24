import CFSG.Blueprint.Chevalley
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two strongly orthogonal roots of G₂

The two conjugated root directions are (1,1) and (1,3). Any signed sum
of these vectors has two even coefficients. Every root has an odd coefficient
because both simple reflections preserve this property.
-/

namespace GI.Simple.ExceptionalBridge.G2

open _root_.CFSG.Blueprint.Chevalley

abbrev Lattice := Fin 2 → ℤ

def point (x y : ℤ) : Lattice := ![x, y]

theorem point_eq (v : Lattice) : v = point (v 0) (v 1) := by
  funext i
  fin_cases i <;> rfl

theorem long_simple : (Pi.single (0 : Fin 2) (1 : ℤ)) = point 1 0 := by
  funext i
  fin_cases i <;> simp [point]

theorem short_simple : (Pi.single (1 : Fin 2) (1 : ℤ)) = point 0 1 := by
  funext i
  fin_cases i <;> simp [point]

theorem neg_point (x y : ℤ) : -point x y = point (-x) (-y) := by
  funext i
  fin_cases i <;> rfl

theorem reflect_long (x y : ℤ) :
    reflect .G2 (0 : Fin 2) (point x y) = point (y-x) y := by
  change point x y - (∑ j : Fin 2, (![2, -1] : Lattice) j * point x y j) •
    Pi.single (0 : Fin 2) (1 : ℤ) = point (y-x) y
  rw [Fin.sum_univ_two, long_simple]
  funext i
  fin_cases i <;> simp [point]
  ring

theorem reflect_short (x y : ℤ) :
    reflect .G2 (1 : Fin 2) (point x y) = point x (3*x-y) := by
  change point x y - (∑ j : Fin 2, (![-3, 2] : Lattice) j * point x y j) •
    Pi.single (1 : Fin 2) (1 : ℤ) = point x (3*x-y)
  rw [Fin.sum_univ_two, short_simple]
  funext i
  fin_cases i <;> simp [point]
  ring

theorem primitive {v : Fin Tag.G2.rank → ℤ} (hv : IsRoot .G2 v) :
    v (0 : Fin 2) % 2 ≠ 0 ∨ v (1 : Fin 2) % 2 ≠ 0 := by
  induction hv with
  | basis i =>
    change Fin 2 at i
    change (Pi.single i (1 : ℤ) : Lattice) 0 % 2 ≠ 0 ∨ (Pi.single i (1 : ℤ) : Lattice) 1 % 2 ≠ 0
    fin_cases i <;> simp
  | @reflect i v _ ih =>
    change Fin 2 at i
    fin_cases i
    · erw [point_eq v, reflect_long]
      change (v (1 : Fin 2) - v (0 : Fin 2)) % 2 ≠ 0 ∨ v (1 : Fin 2) % 2 ≠ 0
      omega
    · erw [point_eq v, reflect_short]
      change v (0 : Fin 2) % 2 ≠ 0 ∨ (3 * v (0 : Fin 2) - v (1 : Fin 2)) % 2 ≠ 0
      omega

def sign (s : Bool) : ℤ := if s then -1 else 1

theorem no_sum (s t : Bool) :
    ¬ IsRoot .G2 (point (sign s) (sign s) + point (sign t) (3 * sign t)) := by
  intro h
  have hp := primitive h
  change (sign s + sign t) % 2 ≠ 0 ∨ (sign s + 3 * sign t) % 2 ≠ 0 at hp
  cases s <;> cases t <;> norm_num [sign] at hp

theorem sum_ne_zero (s t : Bool) :
    point (sign s) (sign s) + point (sign t) (3 * sign t) ≠ 0 := by
  intro h
  have hp := congrFun h 1
  change sign s + 3 * sign t = 0 at hp
  cases s <;> cases t <;> norm_num [sign] at hp

end GI.Simple.ExceptionalBridge.G2
