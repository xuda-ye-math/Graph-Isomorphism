import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Elementary.Homogeneous
import GIReduce.Bound.Ordinary.Elementary.MixedCost
import GIReduce.Bound.Ordinary.Elementary.Actual
import GIReduce.Bound.Ordinary.Elementary.Refined
import GIReduce.Bound.Ordinary.Elementary.Tariff
import GIReduce.Bound.Ordinary.Elementary.Descent
import Isomorphism.Frames

/-!
# Independent check of the paired elementary step

Use the existing classified small solver. The only external calls in the
new dialogue are large simple subquotients. The length and accounting
tests below have no correctness premise on the service or incoming report.
-/

noncomputable section

namespace GI.Verification.ElementaryLargeAudit

open GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary.Elementary
open GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (hb : j.cover.denominator ≤ B.group) (models : GI.CFSG.Factors)
    (z : (j.single hd).Pairs) (f : ∀ q : Task B U k, q.Reply)

def run (U : Slice (j.single hd).J) [B.VectorLayer U] (k : ℕ) :
    Tree B U k (j.single hd).Pairs :=
  step hb (modelAffine models d k) (modelAffine_priced models d k) z

theorem fiber
    (hz : ∀ y : (j.single hd).Source × (j.single hd).Source,
      y ∈ answers z.answer ↔ y.1 ∈ (j.single hd).left.solutions ∧
        y.2 ∈ (j.single hd).right.solutions ∧
        (j.single hd).quotient U y.1 = (j.single hd).quotient U y.2)
    (hf : ∀ q ∈ (run hb models z U k).requests f,
      answers (f q) = {g | q.leaf.job.f g = q.leaf.job.target} ∧
      ∀ a, f q = some a → a.generators.length ≤ (2 * (j.single hd).points)^2) :
    ∀ y : (j.single hd).Source × (j.single hd).Source,
      y ∈ answers ((run hb models z U k).run f).answer ↔
        y.1 ∈ (j.single hd).left.solutions ∧ y.2 ∈ (j.single hd).right.solutions ∧
        (j.single hd).quotient B y.1 = (j.single hd).quotient B y.2 := by
  apply valid hb (modelAffine models d k) (modelAffine_priced models d k) z f hz
  intro q hq
  refine ⟨(hf q hq).1,?_⟩
  rw [Nat.card_eq_fintype_card,pair_card,← two_mul,← sq]
  exact (hf q hq).2

theorem accounting :
    let t := run hb models z U k
    (∀ a, (t.run f).answer = some a → a.generators.length ≤ (j.single hd).measure^108) ∧
    t.localCost f ≤ (localPrice (affineExponent k)).eval (Scales.mk d).F j.measure ∧
    (t.requests f).length ≤ j.measure^(13*6) ∧
    (t.requests f).length * (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (Nat.card (B.factor U)) ∧
    ((t.requests f).map (fun q => Nat.card q.leaf.frame.V)).prod ≤ Nat.card (B.factor U) := by
  let A := modelAffine models d k
  have ha := modelAffine_priced models d k
  refine ⟨short hb A ha z f,priced hb A ha z f,?_,?_,?_⟩
  · have h := calls_priced hb A ha z f
    rw [callPrice,Bound.Monomial.eval,pow_zero,one_mul] at h
    exact h
  · rw [← B.width_eq U v.strict.le]
    exact count_bound hb A ha z f
  · rw [← B.width_eq U v.strict.le]
    exact orders_bound hb A ha z f

theorem leaf (q : Task B U k) :
    let N := q.leaf.frame
    let M := q.entry.frame
    N.action.Simple ∧ Nontrivial N.V ∧
    2^((d+2+Nat.clog 2 (j.single hd).measure)^k) < Nat.card N.V ∧
    ∃ (i : N.G →* M.G) (W : Submodule (ZMod (B.characteristic U)) M.V)
      (π : W →ₗ[ZMod (B.characteristic U)] N.V),
      Function.Injective i ∧ Function.Surjective π ∧
      (∀ x g, N.π.act x g = M.π.act x (i g)) ∧
      ∀ g, ∀ x : W, ∃ y : W, M.action.act (i g) x.val = y.val ∧
        N.action.act g (π x) = π y := by
  let u := q.leaf.source
  exact ⟨q.leaf.simple,q.leaf.frame.dimension_pos_iff.mp q.leaf.positive,
    q.large.trans_eq q.order.symm,u.embed,u.part,u.project,u.faithful,u.onto,u.same,u.carry⟩

#print axioms fiber
#print axioms accounting
#print axioms leaf
#print axioms GI.Vector.Affine.Job.valid_iff
#print axioms GI.Vector.Affine.Job.restored_intersection

variable (F : Ordinary.Frame j) (he : F.Exact) (service : ∀ r : Request F B U k, r.Reply)

def classified (U : Slice (j.single hd).J) [B.VectorLayer U] (k : ℕ) :
    Dialogue F B U k (j.single hd).Pairs :=
  dispatch F he hb (modelAffine models d k) (modelAffine_priced models d k) z

theorem classified_fiber
    (hz : ∀ y : (j.single hd).Source × (j.single hd).Source,
      y ∈ answers z.answer ↔ y.1 ∈ (j.single hd).left.solutions ∧
        y.2 ∈ (j.single hd).right.solutions ∧
        (j.single hd).quotient U y.1 = (j.single hd).quotient U y.2)
    (hf : ∀ r ∈ (classified hb models z F he U k).requests service, r.Good (service r)) :
    ∀ y : (j.single hd).Source × (j.single hd).Source,
      y ∈ answers ((classified hb models z F he U k).run service).answer ↔
        y.1 ∈ (j.single hd).left.solutions ∧ y.2 ∈ (j.single hd).right.solutions ∧
        (j.single hd).quotient B y.1 = (j.single hd).quotient B y.2 :=
  Dispatch.valid F he hb (modelAffine models d k) (modelAffine_priced models d k) z service hz hf

theorem classified_accounting :
    let t := classified hb models z F he U k
    (∀ a, (t.run service).answer = some a → a.generators.length ≤ (j.single hd).measure^108) ∧
    t.localCost service ≤ (Dispatch.price (affineExponent k)).eval (Scales.mk d).F j.measure ∧
    (t.requests service).length ≤ j.measure^(13*6) ∧
    (t.requests service).length * (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (Nat.card (B.factor U)) ∧
    ((t.requests service).map (fun r => Nat.card r.task.leaf.frame.V)).prod ≤
      Nat.card (B.factor U) := by
  let A := modelAffine models d k
  have ha := modelAffine_priced models d k
  refine ⟨Dispatch.short F he hb A ha z service,Dispatch.priced F he hb A ha z service,?_,?_,?_⟩
  · have h := Dispatch.calls F he hb A ha z service
    rw [callPrice,Bound.Monomial.eval,pow_zero,one_mul] at h
    exact h
  · rw [← B.width_eq U v.strict.le]
    exact Dispatch.count F he hb A ha z service
  · rw [← B.width_eq U v.strict.le]
    exact Dispatch.product_bound F he hb A ha z service

include he in
theorem top (q : Task B U k) (t : q.leaf.job.Through (q.top F))
    (h : q.leaf.job.WideOrbit (cap j hd)) :
    GammaHat d (q.top F).range ∧
    Nat.clog 2 (Nat.card (q.top F).range) ≤ F.topLog ∧
    cap j hd < Nat.card (q.top F).range ∧
    (∀ a, t.job.Good a → q.Good (t.pull a)) := by
  exact ⟨q.top_class F he,q.top_size F he,(q.top_input F t h).2.2.2,t.pull_good⟩

#print axioms classified_fiber
#print axioms classified_accounting
#print axioms top
#print axioms Task.on_first
#print axioms Task.on_faithful
#print axioms Task.linear_request
#print axioms Task.perfect_request
#print axioms Task.local_order
#print axioms GI.Vector.Affine.Job.probe
#print axioms GI.Vector.Affine.Job.probes_bound

end GI.Verification.ElementaryLargeAudit

namespace GI.Verification.ElementaryLargeAudit

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion GI.Tables

variable {d : ℕ} (j : Internal d) (hd : 5 ≤ d) (c : Rules) (r : Rates)
    (models : GI.CFSG.Factors)

abbrev outRules := Matching.rules c r modelExponent (affineExponent c.index)

def kit : Matching.Kit c (outRules c r) (Matching.rates r modelExponent)
    j modelExponent (affineExponent c.index) :=
  c.kit (Matching.rates r modelExponent) modelExponent (affineExponent c.index) r.operation
    j (models.aut (d := d)).order (modelAffine models d c.index) (modelAffine_priced models d c.index)
    (Matching.tables r hd models.aut) (Matching.tables_correct r hd models.aut)
    (Matching.tables_priced r hd models.aut)

def mixed := Whole.run hd (models.aut (d := d)).order (kit j hd c r models) r.operation

variable (f : Active.Answers (whole j) hd (outRules c r) c.index)

theorem whole_fiber
    (hf : ∀ y ∈ (mixed j hd c r models).requests f, y.Good (f y)) :
    j.Good ((mixed j hd c r models).run f) :=
  Whole.correct _ _ _ _ _ hf

theorem whole_accounting :
    let t := mixed j hd c r models
    t.localCost f ≤ (Completion.price modelExponent (affineExponent c.index) r.operation
      (Matching.rates r modelExponent)).eval (Scales.mk d).F j.measure ∧
    (t.requests f).length ≤ (Completion.calls modelExponent
      (Matching.rates r modelExponent)).eval (Scales.mk d).P j.measure ∧
    ((t.requests f).map Active.order).prod ≤ Nat.card j.cover.denote ∧
    ((t.requests f).map Active.weight).sum * (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card j.cover.denote) :=
  ⟨Whole.priced _ _ _ _ _,Whole.calls_bound _ _ _ _ _,Whole.product _ _ _ _ _,
    Whole.count _ _ _ _ _⟩

#print axioms actual
#print axioms Task.fixes_type
#print axioms Task.weight
#print axioms Task.witness_drop
#print axioms Frame.abelianPairs_valid
#print axioms Frame.abelianPairs_product
#print axioms Frame.abelianPairs_price
#print axioms Completion.extends_last
#print axioms Completion.reaches
#print axioms Completion.correct
#print axioms Completion.product
#print axioms Completion.priced
#print axioms whole_fiber
#print axioms whole_accounting
#print axioms Available.perfect_good
#print axioms Available.perfect_priced
#print axioms Available.simple_good
#print axioms Available.simple_priced
#print axioms Refined.correct
#print axioms Refined.priced
#print axioms Refined.product

end GI.Verification.ElementaryLargeAudit

namespace GI.Verification.ElementaryLargeAudit

open GI.Faithful.Ordinary.Elementary.Completion
open GI.Vector.Source

#print axioms Homogeneous.correct
#print axioms Homogeneous.priced
#print axioms Homogeneous.product
#print axioms Ticket.child_origin
#print axioms Ticket.child_dimension
#print axioms Origin.two_orbits
#print axioms Origin.adjoint_bound
#print axioms Origin.one_orbit_subgroup
#print axioms layer_faithful
#print axioms Independent.trivial
#print axioms Origin.slots
#print axioms Origin.slot_bound_solvable
#print axioms Origin.slot_bound_classified
#print axioms weight_product
#print axioms weight_log
#print axioms Ticket.last_cost
#print axioms Ticket.mixed_price
#print axioms Ticket.mixed_degree

end GI.Verification.ElementaryLargeAudit
