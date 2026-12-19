import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaFee
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Entry

/-!
# A full orbit entry on the exact simple domains

Use the smaller faithful action for the solver. The answer lies in
the original image group, so the same clipped inverse with its full
kernel produces the required cell. The extra cost is local work only.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Vector.Affine.Job

def deltaWork (r : Rates) (a : ℕ) :=
  (Perfect.raise (cap a) Seed.deltaPower).plus (work r a)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport GI.Bound GI.Faithful GI.Tables GI.Faithful.Ordinary

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)
    {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d} {c : Ordinary.Rules} {r : Rates}
    (hz : N.Bounds (j.single hd).measure) (hm : ∀ O, w.positionCount s O ≤ F.maxLog)
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)
    (O D : w.Orbit s)

def deltaQuery : Query (fun u : F.Request c => u.val.Reply) (w.deltaFrame s O hs hn).Raw :=
  OrbitSolver.solve (w.deltaFrame_class s O hs hn) (w.deltaFrame_bounds s O hs hn h.order hz)
    (w.deltaDegree s O h.order (hm O)) H T
    (w.deltaFrame_simple s O hs hn) (w.deltaJob_nonprincipal s O hs hn D)

def runDeltaEntry : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  .charge (w.deltaFee s O hs hn) <|
    (w.deltaQuery s hs hn hz hm H T h O D).bind fun z =>
      .done (w.orbitEntry s O hs hn D z)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem runDeltaEntry_eq : (w.runDeltaEntry s hs hn hz hm H T h O D).run f =
    w.orbitEntry s O hs hn D ((w.deltaQuery s hs hn hz hm H T h O D).run f) := by
  rw [runDeltaEntry,Query.run,Query.run_bind,Query.run]
  rfl

theorem runDeltaEntry_short (z : GeneratorCoset N.G)
    (he : (w.runDeltaEntry s hs hn hz hm H T h O D).run f = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card N.G) ∧
    z.generators.length ≤ Nat.card P * Nat.card P := by
  rw [w.runDeltaEntry_eq] at he
  exact ⟨w.orbitEntry_log s O hs hn D _ _ he,w.orbitEntry_short s O hs hn D _ _ he⟩

theorem runDeltaEntry_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (w.runDeltaEntry s hs hn hz hm H T h O D).requests f, u.val.Good (f u)) :
    answers ((w.runDeltaEntry s hs hn hz hm H T h O D).run f) =
      (w.orbitSystem s).table x.target O D := by
  rw [w.runDeltaEntry_eq]
  simp only [runDeltaEntry,Query.requests,Query.requests_bind,List.append_nil] at hf
  apply w.orbitEntry_exact s O hs hn D
  apply w.deltaJob_good s O hs hn D
  exact OrbitSolver.correct (w.deltaFrame_class s O hs hn) (w.deltaFrame_bounds s O hs hn h.order hz)
    (w.deltaDegree s O h.order (hm O)) H T (w.deltaFrame_simple s O hs hn)
    (w.deltaJob_nonprincipal s O hs hn D) f ht hp hf

theorem runDeltaEntry_priced (hp : T.Priced) :
    (w.runDeltaEntry s hs hn hz hm H T h O D).localCost f ≤
      (OrbitSolver.deltaWork r a).eval (Scales.mk d).F j.measure ∧
    ((w.runDeltaEntry s hs hn hz hm H T h O D).requests f).length ≤
      (OrbitSolver.calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := OrbitSolver.priced (w.deltaFrame_class s O hs hn)
    (w.deltaFrame_bounds s O hs hn h.order hz) (w.deltaDegree s O h.order (hm O))
    H T (w.deltaFrame_simple s O hs hn) (w.deltaJob_nonprincipal s O hs hn D) f hp
  simp only [runDeltaEntry,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  refine ⟨?_,hc⟩
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval]
  exact Nat.add_le_add ((w.deltaFee_bound s O hs hn h.order hz).trans
    (Nat.pow_le_pow_left (OrbitSolver.cap_bound a j hd) _)) hw

end GI.Vector.Affine.Job.Seed
