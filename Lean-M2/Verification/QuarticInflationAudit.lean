import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Inflation.Classified

/-!
# Independent checks of the ordinary small-index projection

The public check quantifies over every top with trivial cyclic part.
It uses no oracle for a direct problem and no auxiliary service
hypotheses. A separate check of the factor test uses no classification
hypothesis and retains all lifts in the incoming pair coset.
-/

namespace GI.Verify.QuarticInflation

open GI.Faithful GI.Faithful.Layer GI.Quartic.Inflation

variable {d k N e : ℕ} (t : TopQuestion d) (hn : t.measure ≤ N)
    (hi : Nat.clog 2 (Nat.card (t.J.cover.denote ⧸ t.J.subgroup)) ≤ (d+2+Nat.clog 2 N)^k)
    (he : t.J.cyclicLifts = [])

theorem ordinary (main : GI.CFSG.Factors) (hd : 5 ≤ d) (e : ℕ) :
    let z := answer (t := t) ⟨hn,hi⟩ he (affine main d k) (affine_priced main d k) e
    let q := (classifiedPrice k e).param
    (GeneratorCoset.interpret z.1).solutions = t.left.solutions ∩ t.right.solutions ∧
    (∀ u, z.1 = some u → u.generators.length ≤ t.measure^4) ∧
    z.2 ≤ (2^(d^4))^q * N^(26*q) := by
  intro z q
  have hz := solution (t := t) ⟨hn,hi⟩ he (affine main d k) (affine_priced main d k) e hd
  exact ⟨hz.1.1,hz.1.2,hz.2⟩

include hn hi he in
theorem paired (hd : 5 ≤ d) {B U : Slice t.J} (w : PerfectStep B U)
    (x : GeneratorCoset (t.Source × t.Source)) (hx : x.generators.length ≤ t.measure^108) :
    let j : Input d := request t w x
    let M := (2^(d^4)*N^26)^(k+5)
    w.context.seed.order ≤ 2^(d^2) ∧
    j.degree ≤ (2^(d^2) * (Nat.clog 2 N + 1))^(k+4) ∧ j.measure ≤ M^5 ∧
    ∀ z, j.Good z → (j.encodeReply z).length ≤ M^5 ∧
      (∀ y, Inflated.lift (number t w) (Inflated.image t (action w)) x t.faithful
        t.faithful_injective z = some y → y.generators.length ≤ M^7) ∧
      ∀ g, t.quotient U g.1 = t.quotient U g.2 →
        (g ∈ (GeneratorCoset.interpret
          (Inflated.restore (number t w) (Inflated.image t (action w)) x
            t.faithful t.faithful_injective z)).solutions ↔
          g ∈ x.solutions ∧ t.quotient B g.1 = t.quotient B g.2) := by
  intro j M
  have h : SmallIndex k N t := ⟨hn,hi⟩
  refine ⟨seed_order w _,request_degree hd h he w x,request_bits hd h he w x,fun z hz =>
    ⟨reply_bits hd h he w x z hz,fun _ => lift_length hd h he w x hx z hz,fun g hg => ?_⟩⟩
  exact (Inflated.restore_exact _ _ _ _ _ _ hz g).trans
    (and_congr_right fun _ => Inflated.image_iff t (action w) hg)

theorem uniform (main : GI.CFSG.Factors) (k e : ℕ) :
    ∃ q : ℕ, ∀ d, 5 ≤ d →
      (classified main d k e).Correct ∧
      ∀ n r h he, ((classified main d k e).run n r h he).2 ≤
        (2^(d^4))^q * n^(26*q) :=
  ⟨(classifiedPrice k e).param,fun d hd =>
    ⟨classified_correct main d k e,classified_priced main hd k e⟩⟩

#print axioms seed_order
#print axioms request_degree
#print axioms window_price
#print axioms charge_bound
#print axioms chief
#print axioms step_price
#print axioms walk_length
#print axioms walk_price
#print axioms full_answer
#print axioms total_price
#print axioms projection_correct
#print axioms projection_priced
#print axioms classified_correct
#print axioms classified_priced
#print axioms paired
#print axioms ordinary
#print axioms uniform

end GI.Verify.QuarticInflation
