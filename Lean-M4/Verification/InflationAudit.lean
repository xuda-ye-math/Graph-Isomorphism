import GIReduce.Table.Fixed.Prefix.Inflation

/-!
# Independent checks of the small-index reduction

The direct solver is used at a uniform family of parameters. Its cost
hypothesis is a single exponential. The remaining vector solver is
restricted by the order of its space and the action image.
-/

namespace GI.Verification.InflationAudit

open GI.Faithful GI.Faithful.Inflated GI.Faithful.Layer GI.Tables

variable {d k N a b r e : ℕ} (t : TopQuestion d) (hn : t.measure ≤ N)
    (hi : Nat.clog 2 (Nat.card (t.J.cover.denote ⧸ t.J.subgroup)) ≤ (d+2+Nat.clog 2 N)^k)
    (he : t.J.cyclicLifts = [])

theorem ordinary (hd : 5 ≤ d) (ord : Simple.ExceptionalOrder.{0} d a)
    (direct : ∀ D, 5 ≤ D → LargeDirect D (1+(k+Simple.sparseExponent a 0)+1))
    (dc : ∀ D h, (direct D h).Correct)
    (dp : ∀ D h x hx, ((direct D h).run x hx).2 ≤ (2^D)^r)
    (vector : AffineSolver d k) (vp : vector.Priced b) (e : ℕ) :
    let x : Access d k a b e := ⟨hd,ord,direct,dc,vector,vp⟩
    let z := answer (t := t) ⟨hn,hi⟩ he x
    let q := (price k a b e r).param
    (GeneratorCoset.interpret z.1).solutions = t.left.solutions ∩ t.right.solutions ∧
      (∀ u, z.1 = some u → u.generators.length ≤ t.measure^4) ∧
      z.2 ≤ (Scales.mk d).F^q * N^(26*q) := by
  intro x z q
  have hz := solution (t := t) ⟨hn,hi⟩ he x (r := r) dp
  exact ⟨hz.1.1,hz.1.2,hz.2⟩

include hn hi he in
theorem paired {B U : Slice t.J} (w : PerfectStep B U) (D : w.Action a)
    (x : GeneratorCoset (t.Source × t.Source)) (hx : x.generators.length ≤ t.measure^108) :
    let j := request D x N
    let M := capacity d k a N
    j.degree ≤ (Scales.mk (d + Nat.clog 2 N)).P ^ (1+(k+Simple.sparseExponent a 0)+1+1) ∧
      j.measure ≤ M^5 ∧
      ∀ z, j.Good z → (j.encodeReply z).length ≤ M^5 ∧
      (∀ y, lift (number t D N) (image t D) x t.faithful t.faithful_injective z = some y →
        y.generators.length ≤ M^7) ∧
      ∀ g, t.quotient U g.1 = t.quotient U g.2 →
        (g ∈ (GeneratorCoset.interpret
          (restore (number t D N) (image t D) x t.faithful t.faithful_injective z)).solutions ↔
          g ∈ x.solutions ∧ t.quotient B g.1 = t.quotient B g.2) := by
  intro j M
  have h : SmallIndex k N t := ⟨hn,hi⟩
  refine ⟨test_bound t D h he x,request_bits h he D x,fun z hz =>
    ⟨reply_bits h he D x z hz,fun _ => lift_length h he D x hx z hz,fun g hg => ?_⟩⟩
  exact (restore_exact _ _ _ _ _ _ hz g).trans (and_congr_right fun _ => image_iff t D hg)

theorem linked (p : Parameters) (rates : Rates) (m a b : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (L : ∀ d, 5 ≤ d → Inflated.Services p d a b)
    (hc : ∀ d h, (L d h).Correct) (hp : ∀ d h, (L d h).Priced) :
    let S := strategyOfInflation p rates m a b aut L hc hp
    ∀ d (hd : 5 ≤ d) (x : Graph.Payload) (hg : GammaHat d (listGroup x.body.1)),
      x.FaithfulFirst →
      listGroup (S.reply x hd hg) = x.answer ∧
      (S.reply x hd hg).length ≤ x.p*x.p ∧
      (S.raw x hd hg).2 ≤ Budget 1 S.work.param (4*S.work.size) x.encode.length d :=
  payload_of_inflation p rates m a b aut L hc hp

#print axioms ordinary
#print axioms paired
#print axioms linked
#print axioms Inflated.projection_priced
#print axioms PerfectStep.recover
#print axioms Inflated.leaves

end GI.Verification.InflationAudit
