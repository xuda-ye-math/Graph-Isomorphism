import GIReduce.Bound.Ordinary.Enlarge.Quartic.Funding

/-!
# Joint allowance for a homogeneous task

The restriction tests, the induced permutation action and the
selected terminal procedure all fit at once. One local share is
available for further local work on the presenting permutation group.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables

set_option exponentiation.threshold 32768

namespace Model

private theorem work_room {a b c t : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hc : c ≤ t / 3) :
    a + b + c ≤ t := by omega

private theorem calls_room {a c t : ℕ} (ha : a ≤ c) (hc : c ≤ t / 3) :
    a + 2 * c ≤ t := by omega

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find : Monomial) (r : Rates)

/-- The path reserve simultaneously covers the search, the partition
and both parts of a terminal computation, with another local step left. -/
theorem charge (hd : 5 ≤ d) (j : Internal d)
    (hn : 2 ≤ vectorSize (plan base k) j) :
    let t := plan (funded base k find r) k
    let n := vectorSize (plan base k) j
    find.eval (GI.Quartic.workScale d) n + n^96 +
      ((Table.price r).work.eval (Scales.mk d).F n + n^32768) + localWork t.other j ≤ work t j ∧
    (Table.price r).calls.eval (Scales.mk d).P n + 2 * localCalls t.other j ≤ calls t j := by
  let b := funded base k find r
  let t := plan b k
  let n := vectorSize (plan base k) j
  have g := grants base k find r j
  have test : find.eval (GI.Quartic.workScale d) n + n^96 ≤ localWork t.other j :=
    (Reserve.test_bound hd t j find hn).trans g.test
  have done : (Table.price r).work.eval (Scales.mk d).F n + n^32768 ≤ localWork t.other j :=
    RelativeRate.work hd g.permitted hn
  have queries : (Table.price r).calls.eval (Scales.mk d).P n ≤ localCalls t.other j :=
    RelativeRate.calls g.permitted
  exact ⟨work_room test done (stage_work hd (bounds b k).paths j),
    calls_room queries (stage_calls (bounds b k).paths j)⟩

end Model
end GI.Faithful.Ordinary.Frame.Quartic
