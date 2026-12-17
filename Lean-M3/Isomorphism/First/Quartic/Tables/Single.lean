import Isomorphism.Quartic.Graph.Lower.Upper

/-!
# The local transitive calculation in a listed action

Every orbit starts with its distinguished row numbered zero. Its
header is the one shared by the entire upper traversal. The two
private stacks and the saved original packet survive each call.
-/

namespace GI.Quartic.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Tables.Fixed.Quartic.Labels (rows policy kernel)

structure SingleBlock (deg k : ℕ) {r : Rates} (H : Header r) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : Replies w h hf (Fixed.Quartic.innerRates r d)),
    (∀ q : (Fixed.Quartic.innerRates r d).Request (base w h hf) (w.firstTable h hf),
      q.val.Good w.p (g q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let z := (Fixed.Quartic.prepare r (Fixed.task x).image).z
      ∀ {n : ℕ} (ρ : RightAction x.acting (Fin n))
        (hb : z.base.group.comap (Fixed.task x).projection.project ≤ ρ.toPerm.ker)
        (c : Cells x.acting n) (hn : 1 ≤ n), (∀ j, ∃ u, ρ.act ⟨0,hn⟩ u = j) →
        n ≤ ((w.firstTable h hf).measure (base w h hf)) ^ 4 → SmallCells w.p c →
        let D := Label.Orbit.transitive (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Quartic.baseRates r d) (w.firstTable h hf) (by omega) ρ ⟨0,hn⟩
          (rows hd z) (policy hd z (Fixed.task x).projection)
          ((kernel hd z (Fixed.task x).projection).le.trans hb) c
        ∀ s, (localPort (deg + 18)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
          s.reg (42 + deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (H.input hd x ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (Layers.Quartic.reserve x) ^ b)

end GI.Quartic.Table
