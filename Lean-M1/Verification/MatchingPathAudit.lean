import GIReduce.Bound.Ordinary.Matching.Specialize
import GIReduce.Bound.Ordinary.Rows.Assign

/-!
# Checks for the projected matching reduction

A correct table answer gives every solution. One-sided constancy
suffices for equality. The independent checks include the raw
generator cap, the adaptive dialogue, and both prices.
-/

open GI GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {G : Type} [Group G] [DecidableEq G] {d a b m s n : ℕ}

example (x : Matching.Problem d m s n G) (z : Tables.Answer x.Q) (hz : x.table.Good s z) :
    (∀ y, x.restore z = some y → y.generators.length ≤ m^2) ∧
    (∀ g ∈ x.coset.solutions, (∀ i, x.source i = x.target (x.action.act i g)) →
      g ∈ (GeneratorCoset.interpret (x.restore z)).solutions) ∧
    (x.uniformTest = true →
      (GeneratorCoset.interpret (x.restore z)).solutions =
        {g ∈ x.coset.solutions | ∀ i, x.source i = x.target (x.action.act i g)}) := by
  refine ⟨fun _ h => x.restore_length z h,?_,?_⟩
  · rw [x.restore_eq]
    exact x.contains z hz
  · intro h
    ext g
    exact x.restore_exact z hz (x.uniformTest_iff.mp h) g

variable (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (e : ℕ) {c q : Rules}
    (ord : Simple.ExceptionalOrder.{0} d a) {r : Tables.Rates} (K : Matching.Kit c q r j a b)

example (h : Layers.Fits F hd c) : Matching.Fits F hd c ord :=
  Matching.fits_of_mixed F hd c ord h

example (h : Matching.Fits F hd c ord) (f : ∀ z : F.Request q, z.val.Reply) :
    let p := Matching.perform K e h
    ((∀ z ∈ p.requests f, z.val.Good (f z)) → j.Good (p.run f)) ∧
    (p.requests f).length ≤ (Matching.returnCalls a r).eval (Scales.mk d).P j.measure ∧
    p.localCost f ≤ (Matching.returnCost a b e r).eval (Scales.mk d).F j.measure ∧
    Matching.survey e (Matching.start F hd c ord) ≤
      j.measure^3 * (Matching.scanPrice a e).eval (Scales.mk d).F j.measure :=
  ⟨Matching.correct K e h f,Matching.calls_bound K e h f,Matching.priced K e h f,
    (Matching.survey_price K e _).trans (Nat.mul_le_mul_right _ (Matching.round_bound ord _))⟩

example (h : Matching.Blocked (whole j) hd c ord) :
    let B := (Matching.start (whole j) hd c ord).last
    let U := h.obstacle.z.upper
    B.group < U.group ∧ Nonempty (B.VectorLayer U) ∧ B.NoSolvable U ∧
      Frame.allowance (j := j) hd < B.width U ∧
      (d+2+Nat.clog 2 (j.single hd).measure)^c.index < Nat.clog 2 (B.width U) := by
  obtain ⟨hv,hl⟩ := h.elementary (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  exact ⟨h.obstacle.z.strict,hv,h.obstacle.hard,h.obstacle.large,hl⟩

example (A : Matching.Residual c d hd ord) (ha : A.Correct) (hp : A.Priced)
    (V : Inflated.AffineSolver d c.index) (hv : V.Priced b)
    (T : Tables.Reduction r d) (ht : T.Correct) (hc : T.Priced) :
    let B := A.lower e V hv T ht hc
    B.Correct ∧ B.Priced :=
  ⟨A.lower_correct e V hv T ht hc ha,A.lower_priced e V hv T ht hc hp⟩

#print axioms GI.Faithful.Ordinary.Rows.equivariant
#print axioms GI.Faithful.Ordinary.Rows.positions_le
#print axioms GI.Faithful.Ordinary.Matching.Problem.restore_exact
#print axioms GI.Faithful.Ordinary.Matching.correct
#print axioms GI.Faithful.Ordinary.Matching.priced
#print axioms GI.Faithful.Ordinary.Matching.failure
#print axioms GI.Faithful.Ordinary.Matching.Residual.lower_correct
#print axioms GI.Faithful.Ordinary.Matching.Residual.lower_priced
