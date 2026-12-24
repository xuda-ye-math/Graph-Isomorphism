import GIReduce.Bound.LogSquared.Wide.SplitTable
import GIReduce.Bound.LogSquared.Wide.Power

/-!
# Split tables with a transitive permuted power

The simple group need not have polynomial order. Only the count
of requests, their degree and the exact output are certified here.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {S} {e a b k : ℕ} (h : Fits S F c w u N ((d+2)^e)) (x : Tables.Input G)
    {τ : RightAction G (Fin k)} (P : Star.Flags.Parts τ)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : GI.CFSG) (hc : P.Copies x.action T) (ha : ¬ Simple.NaturalAlternating T)
    (hn : 0 < x.rows) (ht : (x.action.comap (P.part Finset.univ).subtype).Transitive)
    (hb : CFSG.Scale.outerPower+1 ≤ b)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ e) (hp : 40008 ≤ a)

def power : Dialogue F c w u (Answer G) :=
  Gate.send h.cap (P.framedPower x.action R R.classBound main hc ha
    (faithful τ) (faithful x.action) [] empty hn ht hb he hp x.cell (room h))

theorem power_trace (f : Inputs F c w u) :
    let Q := power h x P main hc ha hn ht hb he hp
    (Q.requests f).length ≤ (x.rows+2)^Star.routePower a b ∧
      Compact s (Q.run f) ∧ (Checks f Q → x.Good s (Q.run f)) := by
  let Z := P.framedPower x.action R R.classBound main hc ha
    (faithful τ) (faithful x.action) [] empty hn ht hb he hp x.cell (room h)
  obtain ⟨count,shape,short,ok⟩ := P.framed_rate x.action R R.classBound main hc ha
    (faithful τ) (faithful x.action) [] empty hn ht hb he hp x.cell (room h)
    (Gate.replies h.cap f) x.compatible.ternary (stable x)
  obtain ⟨bound,good⟩ := Gate.trace h.cap f Z ((d+2)^e) s ((x.rows+2)^Star.routePower a b)
    ⟨count,shape⟩
  change _ ∧ Compact s ((Gate.send h.cap Z).run f) ∧
    (Checks f (Gate.send h.cap Z) → x.Good s ((Gate.send h.cap Z).run f))
  rw [Gate.run]
  exact ⟨bound,short,fun hq => ⟨ok (good hq),short⟩⟩

end SplitFrame
end GI.LogSquared.Wide
end
