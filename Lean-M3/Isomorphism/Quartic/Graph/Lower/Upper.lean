import Isomorphism.First.Quartic.Radical.Prepare
import GIReduce.Table.Quartic.Service
import Isomorphism.First.Caller.Affine.Rebase

/-!
# Calling the solver above the radical

All calls made during one prepared traversal share one framed header.
Only the row action and the grid change at a call. The logged commands
use the wider presentation inside traversal and the original base on
the physical request port.
-/

namespace GI.Quartic.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.Tables

structure Header (r : Rates) where
  word : ∀ {G : Type} [Group G] {d s : ℕ} {R : Faithful.Numbered d s G} {t : Tables.Input G},
    5 ≤ d → Tables.Residual R t 10 → Bits
  A : ℕ
  b : ℕ
  length : ∀ {G : Type} [Group G] {d s : ℕ} {R : Faithful.Numbered d s G} {t : Tables.Input G}
    (hd : 5 ≤ d) (x : Tables.Residual R t 10), x.Valid →
    (word hd x).length ≤ A * (Layers.Quartic.reserve x) ^ b

namespace Header

variable {r : Rates} (H : Header r) {G : Type} [Group G] {d s n : ℕ}
    {R : Faithful.Numbered d s G} {t : Tables.Input G} (hd : 5 ≤ d) (x : Tables.Residual R t 10)

def framed := Codec.nat.put (H.word hd x).length ++ H.word hd x

def input (ρ : RightAction x.acting (Fin n)) (c : Cells x.acting n) :=
  H.framed hd x ++ (packet x.scope.base ρ c).encode

end Header

structure UpperBlock (deg k : ℕ) {r : Rates} (H : Header r) where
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
        (c : Cells x.acting n), 1 ≤ n → n ≤ ((w.firstTable h hf).measure (base w h hf)) ^ 4 →
        SmallCells w.p c →
        let D := Fixed.Quartic.upper (x := (Fixed.task x).image)
          (Fixed.task x).projection (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Quartic.baseRates r d) (w.firstTable h hf) hd z ρ hb c
        ∀ s, (localPort (deg + 14)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
          s.reg (42 + deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (H.input hd x ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (Layers.Quartic.reserve x) ^ b)

end GI.Quartic.Table
