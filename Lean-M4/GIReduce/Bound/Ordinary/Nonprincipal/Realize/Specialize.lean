import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Budget
import GIReduce.Table.Fixed.Prefix.Matching

/-!
# Local matrix procedure with the verified table algorithm

The only outgoing requests are short ordinary intersections.
The table algorithm and the local request bounds are instantiated
here. The exceptional automorphism estimate is the remaining
classification input to the construction.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)

structure OrbitProcedure (c : Rules) where
  dialogue : Query (fun u : F.Request c => u.val.Reply) (q.OrbitGrid F w)
  correct : ∀ f, (∀ u ∈ dialogue.requests f, u.val.Good (f u)) →
    (q.orbitRows F w).Exact (dialogue.run f)
  short : ∀ f O D z, dialogue.run f O D = some z →
    z.generators.length ≤ Nat.log 2 (Nat.card q.leaf.frame.G) ∧
    z.generators.length ≤ Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points)
  priced : ∀ f, Query.Within (fun u => u.val.measure) f dialogue
    (c.prices.limits (Scales.mk d) j.measure)

variable (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) (c : Rules) (r : Rates) (h : Simple.ExceptionalAut.{0} d a)

def orbitProcedureWith (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) :
    q.OrbitProcedure F w (c.withOrbitEntries r a) where
  dialogue := q.runOrbitEntries F w hn ha hu (c.orbitEntries_support r a j) T h
  correct f := q.runOrbitEntries_exact F w hn ha hu (c.orbitEntries_support r a j) T h f ht hp
  short f O D z he :=
    ⟨q.runOrbitEntries_log F w hn ha hu (c.orbitEntries_support r a j) T h f O D z he,
      q.runOrbitEntries_short F w hn ha hu (c.orbitEntries_support r a j) T h f O D z he⟩
  priced f := by
    obtain ⟨hw,hc⟩ := q.runOrbitEntries_priced F w hn ha hu
      (c.orbitEntries_support r a j) T h f hp
    exact ⟨hw.trans ((Nat.le_add_right _ _).trans (c.orbitEntries_work r a j)),
      hc.trans ((Nat.le_add_right _ _).trans (c.orbitEntries_calls r a j)),
      fun u _ => u.property.bits⟩

def orbitProcedure : q.OrbitProcedure F w (c.withOrbitEntries (Matching.rates r a) a) :=
  q.orbitProcedureWith F w hn ha hu c _ h (Matching.tables r hd h)
    (Matching.tables_correct r hd h) (Matching.tables_priced r hd h)

end GI.Faithful.Ordinary.Elementary.Task
