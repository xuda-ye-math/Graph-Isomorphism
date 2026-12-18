import GIReduce.Table.Primitive.Strategy
import GIReduce.Table.Primitive.Exhaustive
import GIReduce.Table.Primitive.Sections

/-!
# Independent checks of the primitive table reduction

Inspect the concrete branch selector, the cap, the common base and the
unrolled cost exponents. A second correctness test instantiates the
primitive service by exhaustive image enumeration. It needs no primitive
solver hypothesis. That test checks the entire answer set, including
negative answers and the subgroup generators. It gives no polynomial
price for the unrestricted exhaustive implementation. A separate test checks
its price, without a primitive price hypothesis, in the covered cases.

For the priced strategy the remaining local primitive algorithm must
process large primitive actions with image order beyond the cap. The four
faithful-intersection services and the machine simulation are separate
obligations. A query charge here measures operations at the given price.
-/

namespace GI.Verification.PrimitiveTableAudit

open GI.Faithful GI.Tables

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (t : Tables.Input G) (hd : 1 ≤ d)

def P (d : ℕ) := 2 ^ (Nat.clog 2 (d + 2) ^ 2)

theorem threshold :
    limit R t k = (P d * (16 + (t.packet R).encode.length)) ^ (k + 1) := by
  rw [Nat.mul_pow]
  rfl

/-- If replacing the service can change the dialogue, all three tests
must have failed and the target must be reachable. -/
theorem only_hard (p : Layer ρ σ) (a b : Fin m) (c : Cells G n) (hn : n ≤ t.rows)
    (hp : (p.children a).action.Primitive) (A B : PrimitiveService r d k)
    (he : p.resolve R a b c t hd hn hp A ≠ p.resolve R a b c t hd hn hp B) :
    d < (p.children a).points.length ∧ (∃ u, σ.act a u = b) ∧
      (P d * t.measure R) ^ (k + 1) < Nat.card (p.children a).action.toPerm.range := by
  unfold Layer.resolve at he
  split at he
  · exact False.elim (he rfl)
  rename_i hl
  split at he
  · exact False.elim (he rfl)
  rename_i z hz
  refine ⟨Nat.lt_of_not_ge hl, ⟨z.rep, Layer.moves R a b hz⟩, ?_⟩
  unfold Layer.dispatch at he
  split at he
  · exact False.elim (he rfl)
  rename_i h
  have h' := Image.overflow _ _ h
  rw [threshold] at h'
  exact h'

theorem image_test (p : Layer ρ σ) (a : Fin m) :
    (p.scan R a t k).isSome ↔
      Nat.card (p.children a).action.toPerm.range ≤ (P d * t.measure R) ^ (k + 1) := by
  rw [Option.isSome_iff_exists, show (P d * t.measure R) ^ (k + 1) = limit R t k
    from (threshold R t).symm]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hlen, covers⟩ := Image.covers _ _ (Layer.stabilizerList_exact R a) hl
    exact le_trans (Image.range_le _ covers) hlen
  · exact Image.complete _ _

variable (M : PrimitiveService r d k) (f : ∀ q : r.Request R t, q.val.Reply)

theorem empty (ht : t.rows = 0) :
    (M.program hd R t).requests f = [] ∧
      (M.program hd R t).run f = shrink R (some ⟨R.gens, 1⟩) := by
  have hnil : List.finRange t.rows = [] := List.eq_nil_of_length_eq_zero
    (List.length_finRange.trans ht)
  simp only [PrimitiveService.program, Orbit.combine, Query.requests, Query.run, hnil,
    Orbit.loop, Orbit.start, Tables.Input.whole, and_self]

def factor (r : Rates) (k d N : ℕ) :=
  P d ^ (k + 1 + r.localPrice.work.param + r.localPrice.calls.param + r.localPrice.bits.param) *
    N ^ (k + 1 + r.operation + r.localPrice.work.size + r.localPrice.calls.size +
      r.localPrice.bits.size)

/-- The outer base list is included just once. The same original subgroup
and its numbered degree are used on every adaptive branch. -/
theorem priced (hp : M.Priced) :
    let L := factor r k d (16 + (t.packet R).encode.length)
    let p := M.program hd R t
    p.localCost f ≤ L ^ 29 ∧ (p.requests f).length ≤ L ^ 7 ∧
      ∀ q ∈ p.requests f,
        q.val.measure R ≤ L ^ 13 ∧
        1 ≤ q.val.problem.q ∧ q.val.problem.q ≤ d ∧
        q.val.extra.degree ≤ P d ^ r.auxiliary.param *
          (Nat.clog 2 (t.measure R) + 1) ^ r.auxiliary.size ∧
        (addAuxiliary R q.val.extra).gens.length = R.gens.length + q.val.extra.gens.length ∧
        (q.val.problem.input (addAuxiliary R q.val.extra)).degree =
          q.val.problem.q + q.val.problem.q * (s + q.val.extra.degree) := by
  have he := M.program_within hd R t f hp
  rw [PrimitiveCost.final_limits] at he
  exact ⟨he.1, he.2.1, fun q hq =>
    ⟨he.2.2 _ hq, q.val.problem.positive, q.val.problem.short,
      q.property, q.val.base_once R, q.val.degree_eq R⟩⟩

/-- A fully defined residual solver suffices to derive exactness without
assuming the existence of a priced residual solver. -/
theorem exhaustive (k : ℕ)
    (h : ∀ q ∈ ((PrimitiveService.exhaustive r hd k).program hd R t).requests f,
      (GeneratorCoset.interpret (f q)).solutions =
        q.val.problem.left.solutions ∩ q.val.problem.right.solutions ∧
      ∀ z, f q = some z →
        z.generators.length ≤ (q.val.problem.q + q.val.problem.q * (s + q.val.extra.degree)) ^ 2) :
    let a := ((PrimitiveService.exhaustive r hd k).program hd R t).run f
    (a = none ↔ ¬ ∃ g, ∀ i, g ∈ (GeneratorCoset.interpret (t.cell i (t.action.act i g))).solutions) ∧
    (∀ z, a = some z → z.generators.length ≤ s ^ 2 ∧
      ∀ g, g * z.rep⁻¹ ∈ Subgroup.closure {x | x ∈ z.generators} ↔
        ∀ i, g ∈ (GeneratorCoset.interpret (t.cell i (t.action.act i g))).solutions) := by
  let A := PrimitiveService.exhaustive r hd k
  have he : t.Good s ((A.program hd R t).run f) :=
    Orbit.correct hd (A.orbitCalls hd R t) f
      (A.orbit_correct hd R t f (PrimitiveService.exhaustive_correct _ _ _)) h
  dsimp only
  have hsol := he.1
  constructor
  · constructor
    · intro hnone
      rw [show (A.program hd R t).run f = none from hnone] at hsol
      rintro ⟨g, hg⟩
      exact (show g ∈ (GeneratorCoset.interpret (none : Answer G)).solutions
        from hsol.symm ▸ (show g ∈ t.solutions from hg))
    · intro hneg
      cases ha : (A.program hd R t).run f with
      | none => rfl
      | some z =>
        rw [ha] at hsol
        exact False.elim (hneg ⟨z.rep, show z.rep ∈ t.solutions from
          hsol ▸ (show z.rep ∈ (GeneratorCoset.interpret (some z)).solutions
            from mem_rightSet_self _ _)⟩)
  · intro z hz
    rw [show (A.program hd R t).run f = some z from hz] at hsol
    exact ⟨he.2 z hz, fun g => Set.ext_iff.mp hsol g⟩

/-- The price for the exhaustive implementation requires no primitive
oracle when each orbit image is nilpotent, or solvable with degree at
most (d + 2)^2. The ambient kernel need have neither property. -/
theorem automatic_orbits
    (h : ∀ i, let u := t.orbit R i
      Group.IsNilpotent u.action.toPerm.range ∨
      Group.IsSolvable u.action.toPerm.range ∧ u.rows ≤ (d + 2) ^ 2) :
    let L := factor r 3 d (16 + (t.packet R).encode.length)
    let p := (PrimitiveService.exhaustive r hd 3).program hd R t
    p.localCost f ≤ L ^ 29 ∧ (p.requests f).length ≤ L ^ 7 ∧
      ∀ q ∈ p.requests f, q.val.measure R ≤ L ^ 13 := by
  have ha : t.Available R 3 := by
    intro i
    let H := t.hierarchy R i
    rcases h i with hn | ⟨hs, hdeg⟩
    · exact H.available_of_short R t (H.short_nilpotent_image R.classBound)
    · exact H.available_solvable_image R t (Forest.orbit_le R t i) hdeg (by decide)
  have hb := (PrimitiveService.exhaustive r hd 3).within_available R t hd f ha
  rw [PrimitiveCost.final_limits] at hb
  exact hb

/-- The entire adaptive dialogue is
independent of the unneeded primitive implementation. -/
theorem independent (A B : PrimitiveService r d k)
    (h : Nat.card t.action.toPerm.range ≤ (P d * (16 + (t.packet R).encode.length)) ^ (k+1)) :
    A.program hd R t = B.program hd R t := by
  rw [← threshold R t] at h
  exact PrimitiveService.same R t hd A B (t.available_small_image R h)

end GI.Verification.PrimitiveTableAudit

#check GI.strategyOfPrimitive
#print axioms GI.Verification.PrimitiveTableAudit.exhaustive
#print axioms GI.Verification.PrimitiveTableAudit.priced
#print axioms GI.Verification.PrimitiveTableAudit.only_hard
#print axioms GI.Tables.PrimitiveService.reduction_correct
#print axioms GI.Tables.PrimitiveService.reduction_priced
#print axioms GI.payload_of_primitive

#print axioms GI.Verification.PrimitiveTableAudit.automatic_orbits
#print axioms GI.Verification.PrimitiveTableAudit.independent
#print axioms GI.Graph.Payload.automatic_pGroup
#print axioms GI.Graph.Payload.automatic_solvable_rows
#print axioms GI.Tables.Residual.solvable_normal_bot
