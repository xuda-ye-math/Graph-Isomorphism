import GIReduce.Table.Fixed.Power.Graph
import GITheory.Group.LinearRoot.Outer

/-!
# The remaining numerical input for this graph strategy

The known outer-order estimates cover alternating and projective
special linear groups, as well as groups up to any fixed order cutoff.
The residual estimate concerns only solvable subgroups of the outer
group and uses a faithful permutation degree for the simple group.
-/

namespace GI.Simple

def RemainingOuter (b a : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    ¬ NaturalAlternating T → ¬ ProjectiveLinear.{0,0} T → 2^b < Nat.card T →
    ∀ d, EmbedsSym d T → ∀ L : Subgroup (Outer T), Group.IsSolvable L → Nat.card L ≤ d^a

def outerExponent (b a : ℕ) := 2 + max 1 (max (b^2) (max 24 a))

theorem RemainingOuter.bound {b a : ℕ} (h : RemainingOuter b a) :
    OuterDegree.{0} (outerExponent b a) :=
  OuterDegree.of_non_linear (k := b) (a := a) h

end GI.Simple

namespace GI

open GI.Faithful GI.Tables

def outerImageExponent (b a extra : ℕ) := 10 + 2 * Simple.outerExponent b a + extra

variable (p : Parameters) (r : Rates) (multiplicity b a extra : ℕ)
    (bound : Simple.RemainingOuter b a)
    (search : ∀ d, 5 ≤ d → Fixed.Search d (outerImageExponent b a extra))
    (large : ∀ d, 5 ≤ d → Fixed.Large r d (outerImageExponent b a extra))
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (largeCorrect : ∀ d hd, (large d hd).Correct)
    (largePriced : ∀ d hd, (large d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfRemaining : Graph.Strategy :=
  strategyOfOuter p r multiplicity (outerImageExponent b a extra) search large services
    searchPriced largeCorrect largePriced serviceCorrect servicePriced bound.bound
    (Nat.le_add_right _ _)

theorem payload_of_remaining :
    let M := strategyOfRemaining p r multiplicity b a extra bound search large services
      searchPriced largeCorrect largePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
