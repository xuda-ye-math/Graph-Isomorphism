import GIReduce.Bound.Ordinary.Linked.PriceLinked

/-!
# Checks for linked matching

One rooted step is independent, including with an arbitrary number
of linked rows. The full solver returns exactly the pointwise color
constraints. Only correctness assumes valid replies. The compact
answer, work and request bounds hold on any service trace.
-/

open GI GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Linked.Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (f : ∀ y : F.Request c, y.val.Reply)

omit [DecidableEq G] in
example (i : Fin k) (v : ℕ) (z : GeneratorCoset (t.S.isotropy i))
    (h : z.solutions = A.rooted t.S i v t.source t.target) :
    let y := t.stageProblem A i v t.target z R.bounded
    y.S.Independent ∧ y.S.Controlled a ∧
      Nat.clog 2 (Nat.card (t.tagsAt i z)) ≤ Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 n := by
  obtain ⟨L⟩ := R.linked
  let := Finite.of_injective _ t.numbered.injective
  exact ⟨t.stage_independent A R i v t.target z h,
    L.stage_controlled (A.stabilizes _ _ _ _ _ h) R.controlled,by
      simpa only [Nat.card_fin] using R.controlled.root_log (t.groupAt i z)⟩

example (hd : 5 ≤ d) (ht : T.Correct) (hp : T.Priced) :
    let q := t.linked A T R
    ((∀ y ∈ q.requests f, y.val.Good (f y)) →
      (GeneratorCoset.interpret (q.run f)).solutions =
        {g | ∀ i x, t.incidence i x = true → t.source x = t.target (t.S.points.act x g)}) ∧
    (∀ z, q.run f = some z → z.generators.length ≤ m^2) ∧
    q.localCost f ≤ (Linked.Input.linkedWork r p).eval (Scales.mk d).F j.measure ∧
    (q.requests f).length ≤ (Linked.Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  refine ⟨?_,t.linked_short A T R f,t.linked_priced A T R f hd hp⟩
  intro hf
  apply (t.linked_exact A T R f ht hp hf).trans
  simp only [Linked.Input.solutions,System.solutions,System.holds,t.incidence_eq]

#print axioms GI.Faithful.Linked.Linkage.grouped_independent
#print axioms GI.Faithful.Linked.Linkage.independent
#print axioms GI.Faithful.Linked.Linkage.stage_log
#print axioms GI.Faithful.Linked.Input.linked_exact
#print axioms GI.Faithful.Linked.Input.linked_short
#print axioms GI.Faithful.Linked.Input.linked_priced
