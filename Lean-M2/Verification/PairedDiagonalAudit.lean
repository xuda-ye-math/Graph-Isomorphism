import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Height.Paired.Tariff
import GITheory.Group.Classification.Explicit

/-!
# Independent checks on the paired diagonal reduction

The projected rows need not cover the whole marked domain. The
comparison is required exactly on the union of the incumbent rows.
The failure, cost and compression checks make no assumptions about
the replies.
-/

noncomputable section

namespace GI.Verification.PairedDiagonalAudit

open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Stage

private def classifiedPower : ℕ := max 17408 ((2 * GI.CFSG.rootExponent)^2)

variable {G Q : Type} [Group G] [Group Q] {d m s k n e : ℕ}
    (x : Paired d m s k n G Q) {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} (r : Tables.Rates) (hd : 5 ≤ d)
    (models : GI.CFSG.Factors)
    (scope : R.Raised F p e) (left right : Perm n)

theorem source (hm : m ≤ 4 * (F.degree + F.markCount true)) (hs : s ≤ F.degree)
    (hk : k ≤ n) (hn : n ≤ F.markCount true)
    (hg : x.generators.length ≤ m^2) (hq : x.numbered.gens.length ≤ s^2)
    (hG : GammaHat d G)
    (hr : ∀ i, Nat.card (x.B.fiber i) ≤ (Scales.mk d).P ^ sparseExponent classifiedPower 0 * F.maxLog)
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (models : GI.CFSG.Factors) :
    x.Displayed F classifiedPower :=
  x.displayed models.aut.order hm hs hk hn hg hq hG hr ht

def rules (p : Monomial) (e : ℕ) (r : Tables.Rates) :=
  Paired.tariff classifiedPower p e (Matching.rates r classifiedPower)

variable (data : x.Displayed F classifiedPower)

def actual : x.Comparison R (rules p e r) left right :=
  x.comparison hd scope data left right models.aut r

variable (f : R.ShortAnswers (rules p e r))

theorem solutions (h : x.test = true)
    (hf : ∀ y ∈ (actual x r hd models scope left right data).body.requests f,
      (GeneratorCoset.interpret (f y)).solutions =
        y.val.left.solutions ∩ y.val.right.solutions ∧
      ∀ z, f y = some z → z.generators.length ≤ y.val.measure ^ 8) :
    values ((actual x r hd models scope left right data).body.run f) =
      {g | ∀ i t, t ∈ x.B.fiber i →
        left ((x.B.side 0).act t g) = right ((x.B.side 1).act t g)} :=
  (actual x r hd models scope left right data).valid f h hf

theorem arbitrary :
    let b := (actual x r hd models scope left right data).body
    (x.test = false → b.run f = none ∧ b.requests f = []) ∧
    (∀ z, b.run f = some z → z.generators.length ≤ m^2) ∧
    b.localCost f ≤ (rules p e r).prices.work.eval (Scales.mk d).F j.measure ∧
    (b.requests f).length ≤ (rules p e r).prices.calls.eval (Scales.mk d).P j.measure ∧
    ∀ y ∈ b.requests f, y.val.measure ≤ (rules p e r).prices.bits.eval (Scales.mk d).P j.measure :=
  let z := actual x r hd models scope left right data
  ⟨z.reject f,z.short f,z.price f⟩

theorem limits :
    let b := (actual x r hd models scope left right data).body
    ∀ y ∈ b.requests f,
      y.val.topLog ≤ R.scale * (rules p e r).ambient.eval
        (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
      y.val.B.degree + 1 ≤ (R.maxLog + 1) * (rules p e r).base.eval
        (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
      (R.topLog = 0 → y.val.J.logIndex ≤ (d + 2 + Nat.clog 2 j.measure)^e) :=
  fun y _ => ⟨y.property.top,y.property.degree,y.property.index⟩

#print axioms source
#print axioms actual
#print axioms solutions
#print axioms arbitrary
#print axioms limits
#print axioms Paired.rowSize_eq
#print axioms Paired.display_cost
#print axioms Paired.display_options
#print axioms Paired.checked
#print axioms Paired.checked_reject
#print axioms Paired.checked_short
#print axioms Paired.checked_exact
#print axioms Paired.checked_priced
#print axioms Paired.supplied
#print axioms Paired.comparison

end GI.Verification.PairedDiagonalAudit
