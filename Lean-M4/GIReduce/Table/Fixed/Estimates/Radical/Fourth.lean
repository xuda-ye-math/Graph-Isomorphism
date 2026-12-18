import GIReduce.Table.Fixed.Estimates.Radical.Joint

/-!
# Pure order endpoint for a single chief-factor merge

Even when the order bound alone is used, the constructed coordinate
domain still uses the quadratic-logarithm threshold. It is the local
allowance of the label scheme that uses the fourth-power threshold.
-/

namespace GI.Tables.Fixed.Joint.OrderLocator

open GI.Simple GI.Tables.Label

variable {H : Type} [Group H] {d k s N a : ℕ} {x : Section d s H}
    (hd : 5 ≤ d) (hw : x.Wide N k)

theorem fourth_shape (z : Coordinates x a 0) (hn : 16 ≤ N) (ht : x.n ≤ N ^ 4)
    (hs : Factor.ShortPower x.B x.U N) :
    let y := labels hd hw Radical.LocalCap.fourth_bound z
    y.n ≤ (auxiliaryCap (sparseExponent a 0 + 1)).eval (Scales.mk d).P (Nat.clog 2 N + 1) ∧
      allowance y.m y.width ≤ (Radical.fourthCap a).eval (2 ^ ((Scales.mk d).r ^ 4)) N := by
  let t := Radical.fourth d a
  have hq : 2 ^ t ≤ (2 ^ ((Scales.mk d).r ^ 4)) ^ (sparseExponent a 0 ^ 2) :=
    (pow_mul _ _ _).le
  have bound (m u : ℕ) (hm : m ≤ 26 * Nat.clog 2 N + 1)
      (hu : u ≤ Radical.localWidth x.n t) :
      allowance m u ≤ (Radical.fourthCap a).eval (2 ^ ((Scales.mk d).r ^ 4)) N :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hu) _)) (Radical.area hn ht hm hq)
  cases z with
  | numbered z h =>
    have hv := x.width z.coordinates hs
    refine ⟨Shape.points hn hv (h.trans
      (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _))),?_⟩
    exact bound (2 * z.count) (Nat.clog 2 (2 ^ t)) (by omega)
      (by rw [Nat.clog_pow _ _ (by decide)]; exact le_max_left _ _)
  | letters z =>
    have : IsSimpleGroup (Decode.Alt z.v) := alternatingGroup.isSimpleGroup z.enough
    have : Group.IsPerfect (Decode.Alt z.v) := GI.Alternating.perfect z.enough
    have hv := x.width z.coordinates hs
    exact ⟨(z.shape hd hw hn ht hs (by omega)).degree,
      bound (2 * z.count) (20 * (1 + Nat.clog 2 x.n)) (by omega) (le_max_right _ _)⟩

end GI.Tables.Fixed.Joint.OrderLocator
