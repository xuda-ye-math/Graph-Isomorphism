import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaBudget
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Specialize

/-!
# Complete orbit matrix with the exact simple-domain convention

On each ordered pair solve the equation in the representation on
the disjoint union of the selected domains. The interface, work,
calls, bits and the ordinary rules are the same as for the procedure
using the general row alphabet.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.PermutationProgram
open GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) {c : Rules} {r : Rates}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)

def deltaPair (z : q.OrbitRows F w × q.OrbitRows F w) :=
  w.runDeltaEntry (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h z.1 z.2

def runDeltaEntries : Query (fun u : F.Request c => u.val.Reply) (q.OrbitGrid F w) :=
  .charge (layerFee w.points.length (q.gamma F).length) <|
    (Collect.fill none (q.deltaPair F w hn ha hu H T h) (w.orbitPairs (q.gamma F))).bind
      fun g => .done (Function.curry g)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem runDeltaEntries_eq (O D : q.OrbitRows F w) :
    (q.runDeltaEntries F w hn ha hu H T h).run f O D =
      (q.deltaPair F w hn ha hu H T h (O,D)).run f := by
  rw [runDeltaEntries,Query.run,Query.run_bind,Query.run,Function.curry_apply]
  exact Collect.at_index _ _ _ _ (w.orbitPairs_mem (q.gamma F) O D)

theorem runDeltaEntries_short (O D : q.OrbitRows F w) (z : GeneratorCoset q.leaf.frame.G)
    (he : (q.runDeltaEntries F w hn ha hu H T h).run f O D = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card q.leaf.frame.G) ∧
    z.generators.length ≤ Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points) := by
  rw [q.runDeltaEntries_eq] at he
  exact w.runDeltaEntry_short (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h O D f z he

theorem runDeltaEntries_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (q.runDeltaEntries F w hn ha hu H T h).requests f, u.val.Good (f u)) :
    (q.orbitRows F w).Exact ((q.runDeltaEntries F w hn ha hu H T h).run f) := by
  simp only [runDeltaEntries,Query.requests,Query.requests_bind,List.append_nil,
    Collect.requests] at hf
  intro O D
  rw [q.runDeltaEntries_eq]
  exact w.runDeltaEntry_exact (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h O D f ht hp fun u hu' =>
      hf u (List.mem_flatMap.mpr ⟨(O,D),w.orbitPairs_mem (q.gamma F) O D,hu'⟩)

theorem runDeltaEntries_priced (hp : T.Priced) :
    (q.runDeltaEntries F w hn ha hu H T h).localCost f ≤
      (OrbitSolver.totalWork r a).eval (Scales.mk d).F j.measure ∧
    ((q.runDeltaEntries F w hn ha hu H T h).requests f).length ≤
      (OrbitSolver.batchCalls r a).eval (Scales.mk d).P j.measure := by
  simp only [runDeltaEntries,Query.localCost_bind,Query.localCost,Nat.add_zero,Collect.localCost,
    Query.requests_bind,Query.requests,List.append_nil,Collect.requests,OrbitSolver.batchCalls,
    Monomial.product_eval]
  have hh := fun z : q.OrbitRows F w × q.OrbitRows F w =>
    w.runDeltaEntry_same (q.gamma F) z.1 q.leaf.simple hn q.leaf.size
      (fun O => q.orbit_positions F w hn ha O hu) H T h z.2 f hp
  have he := w.orbitPairs_bound (q.gamma F) q.leaf.simple hn q.leaf.size
  refine ⟨?_,(Query.flatMap_length_le _ _ _ (fun z _ => (hh z).2)).trans
    (Nat.mul_le_mul_right _ (he _))⟩
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  refine Nat.add_le_add ?_ ?_
  · rw [Monomial.eval,pow_zero,one_mul,pow_mul]
    exact (layerFee_bound (j.single hd).min_measure
      ((w.row_bound q.leaf.simple hn).trans q.leaf.size.dimension) (q.gamma_length F)).trans
      (Nat.pow_le_pow_left (j.single_size hd) _)
  rw [OrbitSolver.batchWork,Monomial.product_eval]
  exact (Query.map_sum_le _ _ _ (fun z _ => (hh z).1)).trans (Nat.mul_le_mul_right _ (he _))

variable (c r)

def deltaProcedureWith (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) :
    q.OrbitProcedure F w (c.withOrbitEntries r a) where
  dialogue := q.runDeltaEntries F w hn ha hu (c.orbitEntries_support r a j) T h
  correct f := q.runDeltaEntries_exact F w hn ha hu (c.orbitEntries_support r a j) T h f ht hp
  short f := q.runDeltaEntries_short F w hn ha hu (c.orbitEntries_support r a j) T h f
  priced f := by
    obtain ⟨hw,hc⟩ := q.runDeltaEntries_priced F w hn ha hu
      (c.orbitEntries_support r a j) T h f hp
    exact ⟨hw.trans ((Nat.le_add_right _ _).trans (c.orbitEntries_work r a j)),
      hc.trans ((Nat.le_add_right _ _).trans (c.orbitEntries_calls r a j)),
      fun u _ => u.property.bits⟩

def deltaProcedure : q.OrbitProcedure F w (c.withOrbitEntries (Matching.rates r a) a) :=
  q.deltaProcedureWith F w hn ha hu c _ h (Matching.tables r hd h)
    (Matching.tables_correct r hd h) (Matching.tables_priced r hd h)

end GI.Faithful.Ordinary.Elementary.Task
