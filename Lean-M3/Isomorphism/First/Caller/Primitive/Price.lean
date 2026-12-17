import Isomorphism.First.Caller.Primitive.Interface

/-!
# Accounting before and after selection

The selected stabilizer dialogue differs from the full service only
by the outer charge and the final restoration of the transporter.
The scalar span is bounded by a fixed multiple of actual local work.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.Tables

variable {d a : ℕ} (r : Rates) (aut : AutFamily a)
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (Fixed.Prefix.finalRates r a))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)

def core :=
  choose (Fixed.Prefix.engine r hd (aut d hd)) hd (aut d hd)
    (Fixed.Prefix.merge r hd (aut d hd)) x (picked r hd (aut d hd) x)

def full :=
  (services r aut d hd).expand (w.firstBase h hf) (w.firstTable h hf) x

def budget := longCost 10 w h hf f (full r aut hd w h hf x) (adjustInput x)

theorem specification :
    let D := core r aut hd w h hf x
    let E := full r aut hd w h hf x
    Compact w.p (D.run f) ∧ x.restore (D.run f) = E.run f ∧ D.requests f = E.requests f ∧
      work w h hf f x D ≤ budget r aut hd w h hf f x := by
  intro D E
  have hc : Compact w.p (D.run f) := choose_compact _ _ _ _ _ _ _
  have hr : x.restore (D.run f) = E.run f := choose_run _ _ _ _ _ _ _
  have he : D.requests f = E.requests f := choose_requests _ _ _ _ _ _ _
  have hp : D.localCost f ≤ E.localCost f := by
    rw [show D.localCost f = _ from choose_cost (Fixed.Prefix.engine r hd (aut d hd))
      hd (aut d hd) (Fixed.Prefix.merge r hd (aut d hd)) x (picked r hd (aut d hd) x) f]
    exact Nat.le_add_left _ _
  refine ⟨hc,hr,he,?_⟩
  unfold work cost budget longCost Orbits.cost
  rw [he]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hp _) _) _) _

theorem positive : 0 < budget r aut hd w h hf f x := by
  unfold budget longCost Orbits.cost
  omega

theorem span_le :
    span (w.firstBase h hf) (w.firstTable h hf) ≤ 16 * budget r aut hd w h hf f x := by
  change 2 + d + (16+(Orbits.bits w h hf).length) + _ ≤ _
  unfold budget longCost Orbits.cost
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive
