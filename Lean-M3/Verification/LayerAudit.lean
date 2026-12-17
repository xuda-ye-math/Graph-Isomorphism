import GIReduce.Table.Fixed.Prefix.Layers

/-!
# Independent checks of the layer reduction and linked graph strategy

The external projection has all the previous guards, an empty cyclic
list, and a supplied normal subgroup. Its generator bound, normality
and classification are explicit. The graph price concerns the raw
strategy, with machine realization and final compression separate.
-/

namespace GI.Verification.LayerAudit

open GI.Faithful GI.Faithful.Layer GI.Tables

variable {d k N : ℕ} (t : TopQuestion d) (h : BeyondPowers k N t)
    (he : t.J.cyclicLifts = [])

theorem residue (hf : (t.reduced N).tryTerminal (N^26) = none) :
    let x := t.reduced N
    let w := t.barrier h he hf
    let V := ChiefStep.sectionGroup x.J.cover.denominator w.upper.group
    let _ : V.Normal := ChiefStep.section_normal
    x.measure ≤ N^26 ∧
      x.J.cyclicLifts = [] ∧
      x.J.logIndex ≤ (d+2+Nat.clog 2 (N^26))^k ∧
      (Scales.mk d).F * N^26 < Relative.smaller x.left x.right ∧
      listGroup w.upper.gens = w.upper.group ∧
      w.upper.gens.length ≤ x.J.degree^2 ∧
      (Scales.mk d).F * N^26 < Nat.card V ∧
      ((IsMulCommutative V ∧ ∃ p : ℕ, p.Prime ∧ ∀ y : V, y ^ p = 1) ∨
        (Group.IsPerfect V ∧ MinimalNormal V)) := by
  intro x w V hV
  have hs := t.reduced_small h he
  have ha := (t.reduced_failed h he hf).1
  exact ⟨hs.1,t.reduced_empty,hs.2,ha.1.2.2,w.upper.generated,w.upper.length,w.large,
    w.kind.imp And.left id⟩

theorem recovery {r : (t.reduced N).Reply} (hr : (t.reduced N).Good r) :
    let z := t.unwind (t.route N) hr.1
    let a := t.finishPairs z.data
    (GeneratorCoset.interpret a).solutions = t.left.solutions ∩ t.right.solutions ∧
      z.data.visits ≤ (t.J.degree^2 + 1) * 2^(6*t.q) ∧
      ∀ b, z.data.answer = some b → (t.pairBits b).length ≤ t.measure^116 := by
  intro z a
  exact ⟨(t.unwind_good _ hr.1).1, (t.unwind_visits _ hr.1).trans
    (Nat.mul_le_mul_right _ (Plan.levels_bound _)),fun b hb =>
      t.pair_length b (t.unwind_length _ hr hb)⟩

variable (p : Parameters) (r : Rates) (m a : ℕ)
  (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
  (S : ∀ d, 5 ≤ d → LayerServices p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

def strategy := strategyOfLayers p r m a aut S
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

end GI.Verification.LayerAudit

#print axioms GI.Verification.LayerAudit.linked
#print axioms GI.Verification.LayerAudit.residue
#print axioms GI.Verification.LayerAudit.recovery
#print axioms GI.Faithful.LargeProjection.correct
#print axioms GI.Faithful.LargeProjection.priced
#print axioms GI.Faithful.Layer.Slice.representatives_eq
#print axioms GI.Position.Equalizer.bounded_spec
