import GIReduce.Bound.Faithful

/-!
# Independent checks of the faithful recurrence

The tests expose both signs in the original cover and in the quotient.
They also check the two stopping thresholds, the equality case in the
fourth-power guard, the compressed size of a child in its own degree,
and the distinction between a declared dialogue fee and machine work.
-/

namespace GI.Verification.FaithfulAudit

open GI.Faithful

variable {d : ℕ} {p : Parameters}

/-- State membership with the actual inverse-translation convention. -/
def Member (x : Input d) (g : x.cover.group) : Prop :=
  g * x.left.rep⁻¹ ∈ Subgroup.closure {a | a ∈ x.left.generators} ∧
  g * x.right.rep⁻¹ ∈ Subgroup.closure {a | a ∈ x.right.generators}

def BothSigns (x : Input d) (r : x.Reply) : Prop :=
  (r = none ↔ ¬ ∃ g, Member x g) ∧
  (r = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
  ∀ z, r = some z →
    Member x z.rep ∧ z.generators.length ≤ x.degree ^ 2 ∧
    Subgroup.closure {a | a ∈ z.generators} =
      Subgroup.closure {a | a ∈ x.left.generators} ⊓
      Subgroup.closure {a | a ∈ x.right.generators} ∧
    (∀ g, g * z.rep⁻¹ ∈ Subgroup.closure {a | a ∈ z.generators} ↔ Member x g) ∧
    (∀ t, t ∈ (z.project x.cover.project).solutions ↔ t ∈ x.quotientTarget)

theorem exact (x : Input d) (r : x.Reply) (h : x.Good r) : BothSigns x r := by
  refine ⟨?_, x.none_iff _ h, ?_⟩
  · constructor
    · rintro rfl ⟨g, hg⟩
      have he : (∅ : Set x.cover.group) = x.target := h.1
      exact Set.notMem_empty g ((Set.ext_iff.mp he g).mpr hg)
    · intro hempty
      cases r with
      | none => rfl
      | some z => exact False.elim (hempty ⟨z.rep, (x.full_subgroup z h).2⟩)
  · rintro z rfl
    obtain ⟨hs, hr⟩ := x.full_subgroup z h
    exact ⟨hr, h.2 _ rfl, hs, Set.ext_iff.mp h.1, Set.ext_iff.mp (x.project_reply _ h)⟩

/-- Express the integer conditions directly for every edge. -/
def Decreasing (P : ℕ) : Tree → Prop
  | .node s _ _ c =>
    ∀ i, 1 < s ∧ P < s + 2 ∧ (c i).degree ^ 4 ≤ s ^ 3 ∧
      (c i).degree < s ∧ Decreasing P (c i)

theorem decreasing {P a b : ℕ} (t : Tree) (h : t.Branches P a b) : Decreasing P t := by
  induction t with
  | node s w n c ih =>
    rw [Tree.Branches] at h
    rw [Decreasing]
    intro i
    obtain ⟨hr, hc⟩ := h.2 i
    obtain ⟨hs, hp, hv⟩ := recurse_iff.mp hr
    exact ⟨hs, hp, hv, recursive_lt hr, ih i hc⟩

/-- A single pair of exponents must work for all parameters and
every compressed presentation accepted by the public theorem. -/
theorem uniform (p : Parameters) (services : ∀ d, 5 ≤ d → Services p d)
    (hc : ∀ d hd, (services d hd).Correct) (hp : ∀ d hd, (services d hd).Priced) :
    ∃ a b : ℕ, ∀ d (hd : 5 ≤ d) (x : Input d),
      let result := (services d hd).solve x
      BothSigns x result.answer ∧ result.tree.degree = x.degree ∧
      Decreasing (Scales.mk d).P result.tree ∧
      result.tree.cost ≤ Budget 1 a b x.degree d := by
  obtain ⟨a, b, h⟩ := GI.faithful_of_pass p services hc hp
  refine ⟨a, b, ?_⟩
  intro d hd x
  obtain ⟨he, _, hs, hr, ht⟩ := h d hd x
  exact ⟨exact x _ he, hs, decreasing _ hr, ht⟩

/-- Correctness and price promises are unnecessary for the termination
guard, the denominator, and the child's own compression guarantee. -/
theorem child (x : Input d) (y : (layout d).Child x) :
    y.val.degree < x.degree ∧ y.val.degree ^ 4 ≤ x.degree ^ 3 ∧
    y.val.cover.denominator = ⊥ ∧ y.val.measure ≤ (y.val.degree + 2) ^ 5 :=
  ⟨(layout d).child_lt y, (recurse_iff.mp y.property).2.2, y.val.faithful,
    y.val.compressed_size y.val.compact⟩

/-- No assumptions on the supplied services are needed at degrees zero
and one. The root itself returns an empty generator list and identity. -/
theorem degenerate (S : Services p d) (x : Input d) (hx : x.degree ≤ 1) :
    (S.solve x).answer = some ⟨[], 1⟩ ∧
      (S.solve x).tree.nodes = 1 ∧ (S.solve x).tree.cost = 1 := by
  rw [Services.solve, Driver.solve_eq]
  simp [Stage.driver, layout, hx, Services.passes, TwoPass.stage, Input.trivialReply,
    Batch.finish, Query.run, Query.localCost, Query.requests, Tree.nodes, Tree.cost]

/-- Singleton cosets test failure and success even when the two
representatives are arbitrary lifts in a noncommutative group. -/
theorem singletons (x : Input d) (hl : x.left.generators = []) (hr : x.right.generators = [])
    (r : x.Reply) (hg : x.Good r) :
    r = none ↔ x.left.rep ≠ x.right.rep := by
  rw [(exact x r hg).1]
  simp [Member, hl, hr, mul_inv_eq_one]

example : route 17 0 8 = .trivial ∧ route 17 1 8 = .trivial ∧
    route 18 16 8 = .small ∧ route 17 16 8 = .recurse ∧
    route 17 16 9 = .direct ∧ route 17 16 16 = .direct ∧
    route 17 16 0 = .recurse := by decide

/-- A repeated child occurrence pays twice, even when equal inputs
must yield equal answers under the same deterministic solver. -/
theorem repeated {Q : Type} {R : Q → Type} (solve : ∀ q, Result (R q))
    (q : Q) (s fee : ℕ) :
    let request : Query R Unit :=
      .ask q fun _ => .charge fee (.ask q fun _ => .done ())
    ((Batch.collect solve request).finish s).tree.cost =
      fee + ((solve q).tree.cost + (solve q).tree.cost) := by
  dsimp only
  rw [Batch.finish_cost]
  simp [Batch.collect]

/-- This check exhibits the remaining implementation obligation.
A precomputed value in a dialogue has no charge, even when computing
it by exhaustive enumeration would require many operations. -/
theorem fee_boundary (x : Input d) (f : ∀ j : p.First x, j.val.Reply) :
    let q : Query (fun j : p.First x => j.val.Reply) x.Reply :=
      .done (Enumeration.intersection x.toInternal)
    x.Good (q.run f) ∧ q.localCost f = 0 ∧ q.requests f = [] :=
  ⟨Enumeration.intersection_good _, rfl, rfl⟩

end GI.Verification.FaithfulAudit

#print axioms GI.faithful_of_pass
#print axioms GI.Faithful.Driver.solve
#print axioms GI.Faithful.Stage.solve_correct
#print axioms GI.Verification.FaithfulAudit.uniform
#print axioms GI.Verification.FaithfulAudit.degenerate
#print axioms GI.Verification.FaithfulAudit.fee_boundary
