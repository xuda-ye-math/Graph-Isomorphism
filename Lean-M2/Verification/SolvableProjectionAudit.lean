import GIReduce.Table.Fixed.Prefix.Solvable

/-!
# Auditing the projection solver and the remaining service

The first checks use only the solvability of the local quotient and
the size of the packet. The second group expose the extra information
given to a residual call, the affine ledger and the ultimate strategy
parameters. The cost statements concern the declared dialogues.
-/

namespace GI.Verification.SolvableProjectionAudit

open GI.Faithful GI.Faithful.Layer GI.Tables

variable {d k N : ℕ} (t : TopQuestion d)

theorem direct_answer (h : t.measure ≤ N)
    (hs : Group.IsSolvable (t.J.cover.group ⧸ t.J.cover.denominator)) (e : ℕ) :
    let z := t.solveSolvable N hs e
    let b := 2 * (7 + 8 * (19 + (e + 13)))
    (GeneratorCoset.interpret z.1).solutions = t.left.solutions ∩ t.right.solutions ∧
      (∀ a, z.1 = some a → a.generators.length ≤ t.measure^4) ∧
      z.2 ≤ (Scales.mk d).F^b * N^(26*b) ∧
      (t.chain N).last.group = ⊤ ∧
      (t.quotientTask N).anchors.points.length = t.points + t.q ∧
      (t.quotientTask N).terminalVisits (N^26) +
        (t.back (t.quotientTask N).listed_good.1).result.data.visits ≤
          (t.J.degree^2+2) * 2^(6*t.q) := by
  have hz := t.solvable_solution h hs e
  exact ⟨hz.1.1,hz.1.2,hz.2,(t.chain N).complete hs,t.solvable_anchors N hs,
    t.listed_return_visits N⟩

theorem residue (h : BeyondPowers k N t) (he : t.J.cyclicLifts = [])
    (hf : (t.quotientTask N).tryTerminal (N^26) = none) :
    let x := t.quotientTask N
    let w := (t.actionBarrier h he hf).val
    let G := x.J.cover.group
    let U := w.upper.group
    let B := x.J.cover.denominator
    let V := ChiefStep.sectionGroup B U
    let _ : V.Normal := ChiefStep.section_normal
    x.measure ≤ N^26 ∧
      x.J.cyclicLifts = [] ∧
      x.J.logIndex ≤ (d+2+Nat.clog 2 (N^26))^k ∧
      (Scales.mk d).F * N^26 < Relative.smaller x.left x.right ∧
      listGroup w.upper.gens = U ∧ w.upper.gens.length ≤ x.J.degree^2 ∧
      (Scales.mk d).F * N^26 < Nat.card V ∧
      ((IsMulCommutative V ∧ ∃ p : ℕ, p.Prime ∧ ∀ y : V, y ^ p = 1) ∨
        (Group.IsPerfect V ∧ MinimalNormal V)) ∧
      B ⊔ ⁅Subgroup.derivedSeries G (x.J.degree^2),U⁆ = U ∧
      ¬ Group.IsSolvable (G ⧸ B) ∧
      (∀ M : Subgroup G, ∀ _ : M.Normal, B ≤ M → M < U →
        let A := ChiefStep.sectionGroup M U
        let _ : A.Normal := ChiefStep.section_normal
        ¬ Group.IsSolvable (MulAut.conjNormal (H := A)).range) := by
  intro x w G U B V hV
  have hs := t.quotient_small h he
  have ha := t.quotient_failed h he hf
  have hw := (t.actionBarrier h he hf).property
  exact ⟨hs.1,t.quotient_empty N,hs.2,ha.1.2.2,w.upper.generated,w.upper.length,w.large,
    w.kind.imp And.left id,w.generated hw,w.not_solvable hw,hw⟩

example : FiniteAlgebra.Dispatch.Cost.combinedExponent = 864 := rfl

theorem recovery {r : (t.quotientTask N).Reply} (hr : (t.quotientTask N).Good r) :
    let z := t.back hr.1
    (GeneratorCoset.interpret (t.finishPairs z.result.data)).solutions =
      t.left.solutions ∩ t.right.solutions ∧
      z.result.data.visits ≤ (t.J.degree^2 + 1) * 2^(6*t.q) ∧
      z.audit () ≤ z.result.data.visits * (t.measure^6)^FiniteAlgebra.Dispatch.Cost.combinedExponent ∧
      ∀ b, z.result.data.answer = some b → (t.pairBits b).length ≤ t.measure^116 := by
  intro z
  exact ⟨(t.back_good hr.1).1,(t.back_visits hr.1).trans
    (Nat.mul_le_mul_right _ (LinearPlan.levels_bound _)),t.back_billed _,fun b hb =>
      t.pair_length b (t.return_length t.leaves hr hb)⟩

variable (p : Parameters) (r : Rates) (m a : ℕ)
  (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
  (S : ∀ d, 5 ≤ d → SolvableServices p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

def strategy := strategyOfSolvable p r m a aut S
  (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
  (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩)

theorem linked (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
    (hg : GammaHat d (listGroup w.body.1)) (hw : w.FaithfulFirst) :
    let M := strategy p r m a aut S cut ordinary projection direct
    M.params.index = p.index ∧ M.params.domains = p.domains ∧ M.params.fallback = p.fallback ∧
      (∀ g, g ∈ Subgroup.closure {x | x ∈ M.reply w hd hg} ↔
        g ∈ Subgroup.closure {x | x ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
      (M.reply w hd hg).length ≤ w.p * w.p ∧
      (M.raw w hd hg).2 ≤ 1 * 2 ^ (M.work.param * d *
        (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (w.encode.length + 2) ^ (4 * M.work.size) := by
  intro M
  obtain ⟨hm,hl⟩ := M.correct hd w hg hw
  refine ⟨rfl,rfl,rfl,?_,hl,M.price hd w hg⟩
  intro g
  change g ∈ listGroup _ ↔ _
  rw [hm,Graph.Payload.answer,Subgroup.mem_inf,Graph.Payload.acting,Graph.mem_point_string]
  rfl

#print axioms linked
#print axioms direct_answer
#print axioms residue
#print axioms recovery
#print axioms SolvableProjection.correct
#print axioms SolvableProjection.priced
#print axioms TopQuestion.coordinate_bound
#print axioms Layer.Slice.probe_correct
#print axioms Layer.Slice.realized

end GI.Verification.SolvableProjectionAudit
