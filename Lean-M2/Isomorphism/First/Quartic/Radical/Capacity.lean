import Isomorphism.First.Quartic.Tables.Sizes
import Isomorphism.First.Quartic.Radical.Program
import GIReduce.Table.Quartic.Canonical

/-!
# Paying for the unary allowance of the listed solver

One power of two bounds both the cluster-subset enumeration and the
local permutation orders. Its exponent uses the number of clusters and
the width read from the degree. The resulting unary word has polynomial
length in the caller's existing reserve.
-/

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables

def capacity (N : ℕ) := ((16 + N) ^ 2) ^ 26 * (16 + N) * (16 + N) ^ 9444

theorem capacity_poly : Poly capacity := by
  have t := (Poly.const 16).add Poly.input
  exact ((First.Stage.power (First.Stage.power t 2) 26).mul t).mul (First.Stage.power t 9444)

theorem round {n : ℕ} (h : 1 < n) : 2 ^ Nat.clog 2 n ≤ n ^ 2 := by
  have h' := Nat.pow_pred_clog_lt_self 2 h
  calc
    _ ≤ 2 ^ ((Nat.clog 2 n).pred + 1) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h)).symm.le
    _ = 2 ^ (Nat.clog 2 n).pred * 2 := Nat.pow_succ ..
    _ ≤ n * n := Nat.mul_le_mul h'.le h
    _ = n ^ 2 := (pow_two n).symm

private theorem order {u d N C : ℕ} (hu : u ≤ C * d ^ 2) (hs : 2 ^ (d ^ 2) ≤ N) :
    2 ^ u ≤ (16 + N) ^ C := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans ?_
  rw [Nat.mul_comm C,Nat.pow_mul]
  exact Nat.pow_le_pow_left (hs.trans (Nat.le_add_left N 16)) C

theorem capacity_estimate {d m b N : ℕ} (hd : 5 ≤ d)
    (hb : b ≤ 16 + N) (hm : m ≤ 26 * Nat.clog 2 b + 1)
    (hs : requestScale d ≤ N) :
    2 ^ (m + Fixed.Quartic.width d) ≤ capacity N := by
  have hc : 2 ^ Nat.clog 2 b ≤ (16 + N) ^ 2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 hb)).trans
      (round (by omega))
  have hc' : 2 ^ m ≤ ((16 + N) ^ 2) ^ 26 * (16 + N) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
    rw [Nat.pow_succ,Nat.mul_comm 26,Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (by omega)
  have hu : 2 ^ Fixed.Quartic.width d ≤ (16 + N) ^ 9444 :=
    order (Fixed.Quartic.width_le hd) hs
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hc' hu

variable {r : Rates} (j : Lower.Case r)

abbrev height := (Layers.Quartic.marks r j.hd j.x).m + Fixed.Quartic.width j.d

def allowance := 2 ^ height j

theorem allowance_le : allowance j ≤ capacity j.N :=
  capacity_estimate j.hd (j.rows.trans j.bound) (Fixed.Quartic.Labels.clusters j.hd j.z)
    (by unfold Lower.Case.N Layers.Quartic.reserve; omega)

theorem clusters_le : 2 ^ (Layers.Quartic.marks r j.hd j.x).m ≤ allowance j :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem width_le : 2 ^ Fixed.Quartic.width j.d ≤ allowance j :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

end GI.Quartic.Table.Transitive
