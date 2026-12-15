import Isomorphism.First.Caller.Affine.Inner

/-!
# A single orbit in the quotient by the lifted radical

The distinguished point is the first entry in the orbit roster.
The solver receives the same header as the whole upper problem,
followed by the raw packet for this orbit. The four additional
registers belong to the sweep and survive every call.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine.Upper

open GI.RAM GI.RAM.First.Sweep GI.Tables GI.RAM.First.Affine

structure Single {a : ℕ} (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : Replies w h hf (rates r a)),
    (∀ q : (rates r a).Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (g q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : IsMulCommutative F.U,
      let z := (prepared r aut hd (Fixed.task x).image F ha).z
      ∀ {n : ℕ} (ρ : RightAction x.acting (Fin n))
        (hb : z.base.group.comap (Fixed.task x).projection.project ≤ ρ.toPerm.ker)
        (c : Cells x.acting n) (hn : 1 ≤ n), (∀ j, ∃ u, ρ.act ⟨0,hn⟩ u = j) →
        n ≤ ((w.firstTable h hf).measure (base w h hf))^4 → SmallCells w.p c →
        let D := Fixed.Prefix.orbit (x := (Fixed.task x).image)
          (Fixed.task x).projection (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Prefix.baseRates r a) (w.firstTable h hf) hd (aut d hd) z ρ hb ⟨0,hn⟩ c
        ∀ s, (localPort (deg+18)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
          s.reg (42+deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (upperInput w h hf x z ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (price w h hf g x D)^b)

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine.Upper
