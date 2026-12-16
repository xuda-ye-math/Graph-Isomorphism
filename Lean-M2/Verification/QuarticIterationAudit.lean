import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Width

/-!
# Independent checks of paired rank descent

The terminal pair must cover both normalized sides. Pulling back the
intersection of its two cosets must recover the complete shifted answer,
including an empty intersection. The numerical test also covers zero
width and uses no correctness assumption on the replies.
-/

namespace GI.Verify.QuarticIteration

open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    {x : Presented d m s k n G Q} {j i : Internal d} {R : Frame j} {F : Frame i}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (A B : x.Side) (u : Perm n) [DecidableEq Q]
    (initial : Trial F a (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)
    (f : R.ShortAnswers c)

theorem all_replies (hd : 5 ≤ d) (hp : T.Priced) :
    let D := Iteration.fixed A B u initial first second ord scope U T fee
    D.localCost f ≤ (8 * (s+n)^2 + 3) *
      ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure + fee) ∧
    (D.requests f).length ≤ (8 * (s+n)^2 + 3) *
      (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure ∧
    ∀ y ∈ D.requests f, y.val.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure := by
  have h := Iteration.fixed_price A B u initial first second ord scope U T fee f hd hp
  rw [Iteration.count_quadratic] at h
  exact ⟨h.1,h.2,fun y _ => y.property.bits⟩

theorem zero_width : Iteration.count 0 0 = 3 ∧ Iteration.fuel 0 0 = 1 := by decide

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem recovery (hi : initial.Exact (A.equality B u))
    (hl : ∀ z, (first z).Exact (J.firstSet z.value))
    (hr : ∀ z, (second z).Exact (J.secondSet z.value))
    (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (Iteration.fixed A B u initial first second ord scope U T fee).requests f,
      y.val.Good (f y)) :
    match (Iteration.fixed A B u initial first second ord scope U T fee).run f with
    | none => J.expanded u = ∅
    | some l =>
      l.packet.left.Covers J.first.schedule ∧ l.packet.right.Covers J.second.schedule ∧
      l.first.generators.length ≤ (s+n)^2 ∧ l.second.generators.length ≤ (s+n)^2 ∧
      ∀ w : Answer l.packet.C.group, values w = l.first.solutions ∩ l.second.solutions →
        let out := A.restorePair B l.packet.value u l.packet.inside w
        values out = J.expanded u ∧ Tables.Compact ((s+n)+(s+n)) out := by
  have h := Iteration.fixed_exact A B u initial first second ord scope U T fee f J hi hl hr ht hp hf
  cases he : (Iteration.fixed A B u initial first second ord scope U T fee).run f with
  | none => rw [he] at h; exact h
  | some l =>
    rw [he] at h
    change J.Correct l at h
    refine ⟨J.first_cover _ u l.packet.inside h.fixed,J.second_cover _ u l.packet.inside h.fixed,
      l.first_length,l.second_length,?_⟩
    intro w hw
    rw [h.first,h.second] at hw
    exact ⟨J.recover _ u l.packet.inside h.fixed hw,A.restorePair_short B _ _ _ w⟩

#print axioms Iteration.loop_exact
#print axioms Iteration.loop_priced
#print axioms Presented.Side.rank_strict
#print axioms Presented.Side.Join.turn_advances
#print axioms Iteration.round_exact
#print axioms Iteration.round_price
#print axioms Iteration.fixed_exact
#print axioms Iteration.fixed_price
#print axioms Iteration.count_le
#print axioms all_replies
#print axioms zero_width
#print axioms recovery

end GI.Verify.QuarticIteration
