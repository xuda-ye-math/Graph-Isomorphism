import GITheory.Table.Block.Order
import GIReduce.Table.Primitive.Exhaustive

/-!
# How large a residual block must be

The capped image search succeeds exactly up to its cardinality threshold.
If it fails after the short-block test, the primitive order bound gives
a lower bound on the number of children in terms of the original packet
and degree. Both filters are independent of earlier answers.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s k n m : ℕ} (R : Numbered d s G)
    (t : Tables.Input G)

def logThreshold (d k N : ℕ) :=
  ((Nat.clog 2 (d+2)) ^ 2 + Nat.log 2 N) * (k+1)

theorem threshold_le : 2 ^ logThreshold d k (t.measure R) ≤ limit R t k := by
  have hn := t.min_measure R
  rw [logThreshold, Nat.pow_mul, Nat.pow_add 2, Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (x := t.measure R) (by omega)) _)

namespace Layer

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m)

theorem scan_iff :
    (p.scan R a t k).isSome ↔ Nat.card (p.children a).action.toPerm.range ≤ limit R t k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hlen, h⟩ := Image.covers _ _ (stabilizerList_exact R a) hl
    exact le_trans (Image.range_le _ h) hlen
  · exact Image.complete _ _

theorem scan_of_points (hd : 5 ≤ d) (hp : (p.children a).action.Primitive)
    (hl : d < (p.children a).points.length)
    (hn : 97 * (p.children a).points.length ≤ logThreshold d k (t.measure R)) :
    (p.scan R a t k).isSome := by
  rw [scan_iff]
  exact le_trans
    (Image.large_primitive_order _ hd hl (R.classBound.subgroup _) hp)
    (le_trans (Nat.pow_le_pow_right (by decide) hn) (threshold_le R t))

end Layer

namespace Residual

variable {R t} (x : Residual R t k)

theorem class_image : GammaHat d (x.p.children x.a).action.toPerm.range :=
  Image.class_image _ (R.classBound.subgroup _)

theorem excludes_alternating (hd : 5 ≤ d) :
    ¬ alternatingGroup (x.p.children x.a).Index ≤ (x.p.children x.a).action.toPerm.range :=
  Image.excludes_alternating _ hd x.large (R.classBound.subgroup _)

theorem image_order (hd : 5 ≤ d) :
    Nat.card (x.p.children x.a).action.toPerm.range ≤ 2 ^ (97 * (x.p.children x.a).points.length) :=
  Image.large_primitive_order _ hd x.large (R.classBound.subgroup _) x.primitive

theorem above_threshold (hd : 5 ≤ d) :
    logThreshold d k (t.measure R) < 97 * (x.p.children x.a).points.length := by
  by_contra! hn
  exact x.order.not_ge (le_trans (x.image_order hd)
    (le_trans (Nat.pow_le_pow_right (by decide) hn) (threshold_le R t)))

end Residual

end GI.Tables
