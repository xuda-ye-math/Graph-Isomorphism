import GIReduce.Table.Primitive.Available

/-!
# Guaranteed cost without a primitive service on locally available inputs

Always run the same, completely specified reduction. For every input it
is correct given valid short intersection answers. Whenever all primitive
levels fit one of the two local tests, its price is polynomial on the
table scale. Availability is a sufficient condition on the input. The
algorithm need not evaluate that condition before starting.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s k : ℕ} (R : Numbered d s G)
    (t : Tables.Input G) (hd : 1 ≤ d)

namespace Input

def Available (k : ℕ) := ∀ i, (t.hierarchy R i).available R t k = true

instance : Decidable (t.Available R k) :=
  inferInstanceAs (Decidable (∀ i, (t.hierarchy R i).available R t k = true))

theorem available_of_short (h : t.shortHierarchy R) : t.Available R k :=
  fun i => (t.hierarchy R i).available_of_short R t ((t.shortHierarchy_iff R).mp h i)

theorem available_of_points (hd' : 5 ≤ d)
    (h : ∀ i, (t.orbit R i).rows ≤ d ∨
        97 * (t.orbit R i).rows ≤ logThreshold d k (t.measure R)) : t.Available R k := by
  intro i
  rcases h i with hs | hl
  · exact (t.hierarchy R i).available_of_short R t ((t.hierarchy R i).short_of_rows hs)
  · exact (t.hierarchy R i).available_of_points R t hd' hl

end Input

namespace PrimitiveService

variable {r : Rates} (M M' : PrimitiveService r d k)

theorem same (h : t.Available R k) : M.program hd R t = M'.program hd R t := by
  have he : M.orbitCalls hd R t = M'.orbitCalls hd R t := by
    funext i
    exact congrArg (Query.charge _) ((t.hierarchy R i).run_same R t hd _ _ M M' (h i))
  rw [program, program, he]

theorem within_available (f : ∀ q : r.Request R t, q.val.Reply) (h : t.Available R k) :
    Query.Within (fun q => q.val.measure R) f (M.program hd R t)
      ((PrimitiveCost.rates r k).limits (Scales.mk d) (t.measure R)) :=
  M.program_within_of_runs hd R t f (fun i =>
    (t.hierarchy R i).run_local R t hd _ _ M f (h i)
      (Tree.compress_small R (t.orbit R i).cell))

end PrimitiveService

namespace Automatic

variable (e k : ℕ)

def rates := PrimitiveCost.rates (One.rates e) k

def algorithm : Reduction (rates e k) d :=
  (PrimitiveService.exhaustive (One.rates e) hd k).reduction hd

theorem correct : (algorithm hd e k).Correct :=
  PrimitiveService.exhaustive_reduction_correct _ _ _

theorem within (f : ∀ q : (rates e k).Request R t, q.val.Reply) (h : t.Available R k) :
    Query.Within (fun q => q.val.measure R) f ((algorithm hd e k).expand R t)
      ((rates e k).limits (Scales.mk d) (t.measure R)) :=
  (PrimitiveService.exhaustive (One.rates e) hd k).within_available R t hd f h

variable {p : Parameters} (S : Services p d)

def solve : Result (Answer G) := (algorithm hd e k).solve S R t

theorem solve_correct (hc : S.Correct) : t.Good s (solve R t hd e k S).answer :=
  (algorithm hd e k).solve_correct S R t (correct _ _ _) hc

theorem solve_cost (hd' : 5 ≤ d) (h : t.Available R k) (hc : S.Correct) (hp : S.Priced) :
    (solve R t hd e k S).tree.cost ≤
      ((rates e k).tableWork p).eval (Scales.mk d).F (t.measure R) := by
  let r := rates e k
  let T := algorithm hd e k
  let f := fun q : r.Request R t => (q.val.solve R S r.operation).answer
  have hw := within R t hd e k f h
  have he : Query.Within (fun q => q.val.measure R) f (T.expand R t)
      (r.mixed.limits (Scales.mk d) (t.measure R)) :=
    ⟨le_trans hw.1 (r.localPrice.work.work_eval (sc := ⟨d⟩)
      (by change 2 ≤ d; omega) _), hw.2⟩
  rw [solve, Reduction.solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    he _ (shortWork p r.operation) (fun q _ => q.val.solve_cost R S r.operation hd' hc hp)

end Automatic

end GI.Tables
