import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Order
import GIReduce.Bound.Ordinary.Nonprincipal.Ledger

/-!
# Per-component and total log order charges

Identify an orbit summand with its quotient. All such summands
have equal dimension by transitivity, so each receives its exact
share of the global dimension budget.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Bound.CurrentTop Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbitComponent_dimension :
    finrank (ZMod p) ((w.orbitSystem s).Component O) =
      w.positionDimension * w.positionCount s O := by
  have he (D : w.Orbit s) : finrank (ZMod p) ((w.orbitSystem s).Component D) =
      finrank (ZMod p) ((w.orbitSystem s).Component O) := by
    rw [w.orbit_dimension s D hs hn,w.orbit_dimension s O hs hn]
    obtain ⟨g,hg⟩ := (w.orbitSystem s).transitive O D
    rw [← hg,← (w.orbitSystem s).moves_piece]
    exact (LinearEquiv.ofBijective _ (N.action.bijective g)).finrank_map_eq _
  have hm := w.orbit_dimensions s hs hn
  simp_rw [he] at hm
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hm
  have hc : Fintype.card (w.Orbit s) = (w.orbitLayer s).count := Fintype.card_fin _
  rw [hc] at hm
  have h := w.orbitPositionDimension_mul s O hs hn
  rw [Nat.mul_assoc,Nat.mul_comm (w.positionCount s O)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt O.isLt) (hm.trans h.symm)

theorem orbitComponent_order (models : GI.CFSG.Factors) (hd : 5 ≤ d) (hp : p ≤ d) :
    Nat.clog 2 (Nat.card (w.OrbitImage s O)) ≤
      16 * eta d * finrank (ZMod p) ((w.orbitSystem s).Component O) := by
  rw [w.orbitComponent_dimension s O hs hn,← Nat.mul_assoc]
  exact (Nat.clog_mono_right _ (w.orbitImage_card_le s O hs hn)).trans
    (w.orbitAut_order s O hs hn models hd hp)

end GI.Vector.Affine.Job.Seed

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Bound.CurrentTop
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (models : GI.CFSG.Factors)

include hn models

theorem orbit_log_local (O : q.OrbitRows F w) :
    Nat.clog 2 (Nat.card (q.OrbitK F w O)) ≤ 16 * eta d * q.orbitDimension F w O :=
  w.orbitComponent_order (q.gamma F) O q.leaf.simple hn models hd q.leaf.size.characteristic

theorem orbit_log_sum :
    ∑ O : q.OrbitRows F w, Nat.clog 2 (Nat.card (q.OrbitK F w O)) ≤ 16 * eta d * q.mass :=
  w.orbitImage_order_sum (q.gamma F) q.leaf.simple hn models hd q.leaf.size.characteristic

theorem orbit_log_product :
    ∏ O : q.OrbitRows F w, Nat.card (q.OrbitK F w O) ≤ 2 ^ (16 * eta d * q.mass) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (q.orbit_log_sum F w hn models))
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => Nat.le_pow_clog (by decide) _)

end GI.Faithful.Ordinary.Elementary.Task
