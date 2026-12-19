import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaEntry

/-!
# Retaining the ordinary entry budget

The preparation bound took a full extra power above the larger of
recognition and restoration. Its base is at least sixteen. Five
summands suffice for both preparations and the exact chart, so that
same power pays for all of them.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful GI.Tables GI.Tables.Fixed.Recognition

private theorem enough {b : ℕ} (hb : 8 ≤ b) :
    51 ≤ max 25 (max (7*b) (7*4) + 1 + 1) + 1 := by omega

private theorem recognition_large : 51 ≤ recognitionPower := by
  unfold recognitionPower
  apply enough
  unfold cutoff
  have h (m : ℕ) (hm : 3 ≤ m) : 8 ≤ 2^m :=
    (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hm)
  exact h 780 (by decide)

private theorem absorb {x y z n r : ℕ} (hn : 5 ≤ n) (hr : 51 ≤ r)
    (hx : x ≤ n^r) (hy : y ≤ n^27) (hz : z ≤ n^51) :
    (x+y) + ((x+y) + z) ≤ n^(max r 27 + 1) := by
  have hp : 0 < n := by omega
  have hu := hx.trans (Nat.pow_le_pow_right hp (le_max_left r 27))
  have hv := hy.trans (Nat.pow_le_pow_right hp (le_max_right r 27))
  have hw := hz.trans (Nat.pow_le_pow_right hp (hr.trans (le_max_left r 27)))
  rw [pow_succ]
  exact (show (x+y) + ((x+y)+z) ≤ n^(max r 27) * 5 by omega).trans (Nat.mul_le_mul_left _ hn)

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

theorem deltaFee_same {n a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) (hz : N.Bounds n) :
    w.deltaFee s O hs hn ≤ projectedCap d (orbitScale d a * n) ^ orbitPower := by
  have hl := Nat.le_mul_of_pos_left n (orbitScale_pos d a)
  have hx : orbitScale d a * n ≤ projectedCap d (orbitScale d a * n) :=
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hz' : N.Bounds (orbitScale d a * n) :=
    ⟨hz.large.trans hl,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left hl _),
      hz.width.trans (Nat.pow_le_pow_left hl _),hz.points.trans (Nat.pow_le_pow_left hl _),
      hz.gens.trans (Nat.pow_le_pow_left hl _)⟩
  have h₅ := (by decide : 5 ≤ 16).trans (hz'.large.trans hx)
  have h₂ := (by decide : 2 ≤ 5).trans h₅
  have hm := w.orbitDegree_size s O hs hn h hz
  rw [Fintype.card_fin] at hm
  have hr := (w.recognition_bound (w.orbitRep s O) hz').trans (Nat.pow_le_pow_left hx _)
  have hu := (w.orbitRaw_bound s O hs hn hz' hm).trans (Nat.pow_le_pow_left hx _)
  have hb := Frame.lift_fee (w.orbitCover_bounds s O hs hn hz') hm
  have hc := (w.chartUnits_bound s O hz' ((w.deltaWidth_le s O).trans hm)).trans
    (Nat.pow_le_pow_left hx _)
  exact absorb h₅ recognition_large hr (Size.plus h₂ hu hb) hc

open GI.Bound GI.Faithful.Ordinary

variable {a : ℕ} {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d}
    {c : Ordinary.Rules} {r : Rates}
    (hz : N.Bounds (j.single hd).measure) (hm : ∀ O, w.positionCount s O ≤ F.maxLog)
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (D : w.Orbit s)
    (f : ∀ u : F.Request c, u.val.Reply)

theorem runDeltaEntry_same (hp : T.Priced) :
    (w.runDeltaEntry s hs hn hz hm H T h O D).localCost f ≤
      (OrbitSolver.entryWork r a).eval (Scales.mk d).F j.measure ∧
    ((w.runDeltaEntry s hs hn hz hm H T h O D).requests f).length ≤
      (OrbitSolver.calls r a).eval (Scales.mk d).P j.measure := by
  refine ⟨?_,(w.runDeltaEntry_priced s hs hn hz hm H T h O D f hp).2⟩
  simp only [runDeltaEntry,Query.localCost,Query.localCost_bind,Nat.add_zero]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval]
  exact Nat.add_le_add ((w.deltaFee_same s O hs hn h.order hz).trans
    (Nat.pow_le_pow_left (OrbitSolver.cap_bound a j hd) _))
    (OrbitSolver.priced (w.deltaFrame_class s O hs hn)
      (w.deltaFrame_bounds s O hs hn h.order hz) (w.deltaDegree s O h.order (hm O))
      H T (w.deltaFrame_simple s O hs hn) (w.deltaJob_nonprincipal s O hs hn D) f hp).1

end GI.Vector.Affine.Job.Seed
