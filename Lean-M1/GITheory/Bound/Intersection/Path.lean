import GITheory.Bound.Intersection.Recurrence
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# I4. Path estimates

A path records the degree and actual arity at each nonterminal node visited.
Stopping before a leaf is allowed. Degree zero can occur only as a terminal
node and hence contributes no logarithm.
-/

namespace GI.Faithful.Tree

inductive Path : Tree → List (ℕ × ℕ) → Prop where
  | stop (t : Tree) : Path t []
  | descend {s w n : ℕ} {c : Fin n → Tree} {l : List (ℕ × ℕ)}
      (i : Fin n) : Path (c i) l → Path (node s w n c) ((s, n) :: l)

variable {t : Tree} {P a b : ℕ} {l : List (ℕ × ℕ)}

theorem path_length (h : t.Branches P a b) (hp : t.Path l) : l.length ≤ t.degree := by
  induction hp with
  | stop => simp
  | descend i _ ih =>
    rw [Branches] at h
    rw [List.length_cons, degree]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (h.2 i).2) (recursive_lt (h.2 i).1))

theorem path_branch_product (h : t.Branches P a b) (hp : t.Path l) :
    (l.map Prod.snd).prod ≤ weight a b t.degree := by
  induction hp with
  | stop => exact weight_pos _ _ _
  | descend i _ ih =>
    rw [Branches] at h
    rw [List.map_cons, List.prod_cons, degree]
    exact le_trans (Nat.mul_le_mul_left _ (ih (h.2 i).2)) (edge_weight (h.2 i).1 h.1)

theorem path_degree_product (h : t.Branches P a b) (hp : t.Path l) :
    (l.map Prod.fst).prod ≤ (max 1 t.degree) ^ 4 := by
  induction hp with
  | stop => exact Nat.one_le_pow _ _ (by omega)
  | @descend s w n c l i _ ih =>
    rw [Branches] at h
    have hs := (recurse_iff.mp (h.2 i).1).1
    rw [List.map_cons, List.prod_cons, degree, max_eq_right hs.le]
    exact le_trans (Nat.mul_le_mul_left s
      (le_trans (ih (h.2 i).2) (child_power (h.2 i).1))) Nat.pow_succ'.symm.le

/-- The logarithmic path estimate is for positive nonterminal degrees only. -/
theorem path_log_sum (h : t.Branches P a b) (hp : t.Path l) :
    (l.map (fun p => Real.logb 2 p.1)).sum ≤
      4 * Real.logb 2 (max 1 t.degree : ℕ) := by
  induction hp with
  | stop t =>
    have ht : (1 : ℝ) ≤ (max 1 t.degree : ℕ) := by
      exact_mod_cast (show 1 ≤ max 1 t.degree by omega)
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ht)
  | @descend s w n c l i _ ih =>
    rw [Branches] at h
    have hs := (recurse_iff.mp (h.2 i).1).1
    have hv : 1 ≤ max 1 (c i).degree := le_max_left _ _
    have he : ((max 1 (c i).degree : ℕ) : ℝ) ^ 4 ≤ (s : ℝ) ^ 3 := by
      exact_mod_cast child_power (h.2 i).1
    have hv' : (0 : ℝ) < (max 1 (c i).degree : ℕ) := by exact_mod_cast hv
    have hlog := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (by positivity) he
    rw [Real.logb_pow, Real.logb_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    rw [List.map_cons, List.sum_cons, degree, max_eq_right hs.le]
    exact le_trans (add_le_add_right (ih (h.2 i).2) _) (by
      simp only
      linarith only [hlog])

end GI.Faithful.Tree
