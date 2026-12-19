import Isomorphism.SingleExponential.Auxiliary.Central.Chart
import Isomorphism.SingleExponential.Auxiliary.Central.Trial
import Isomorphism.SingleExponential.Auxiliary.Central.AxisSum

/-!
# The action on lifted labels

The packet tells which copy is reached and which group element remains
at the origin. The return acts on the second coordinate by the cut
permutation. Both numbers are read without listing the ambient group.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

namespace Family

variable (q : Family) (i : q.I)

abbrev places := Axes.fin (q.packet i).tails.length
abbrev regions := Axes.fin (q.cuts i).rows.length
abbrev pairs : Axes (q.marking i).Z := (q.places i).product (q.regions i)
abbrev tail := Central.Positions.t (q.packet i)

def residual (z : q.Place i) (g : q.v.G) (y : q.Place i) := q.tail i z * g * (q.tail i y)⁻¹

theorem residual_iff (z : q.Place i) (g : q.v.G) (y : q.Place i) :
    q.residual i z g y ∈ q.P.derived i ↔ y = (q.marking i).ρ.act z g :=
  (Central.Positions.hit (q.packet i) g z y).trans eq_comm

theorem origin_iff (z : q.Place i) :
    q.tail i z ∈ q.P.derived i ↔ z = (q.marking i).origin := by
  let R := q.packet i
  change _ ↔ z = (Central.Positions.order R).symm (QuotientGroup.mk 1)
  rw [Equiv.eq_symm_apply]
  change _ ↔ QuotientGroup.mk ((q.tail i z)⁻¹) = (QuotientGroup.mk 1 : q.v.G ⧸ q.P.derived i)
  rw [QuotientGroup.eq,inv_inv,mul_one]

theorem return_act (z : q.Place i) (g : q.v.G) :
    q.v.act (q.residual i z g ((q.marking i).ρ.act z g)) = ((q.marking i).c z g).val := rfl

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem places : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).places (i a)) :=
  ⟨(h.atLabel i hi).arithmetic,Atom.Probe.count (l := fun a => ((q a).packet (i a)).tails)
    (f := fun a => (q a).v.act) (h.tails i hi)⟩

theorem regions : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).regions (i a)) :=
  ⟨(h.atLabel i hi).arithmetic,(h.cuts i hi).count⟩

theorem pairs : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).pairs (i a)) :=
  (h.places i hi).product (h.regions i hi)

theorem tail (z : ∀ a, (q a).Place (i a)) (hz : Num Γ (fun a => (z a).val)) :
    Scan.Table Γ (fun a => (q a).v.act ((q a).tail (i a) (z a))) :=
  Atom.Probe.get (l := fun a => ((q a).packet (i a)).tails)
    (f := fun a => (q a).v.act) (h.tails i hi) h.degree (i := z) hz

theorem origin : Num Γ (fun a => ((q a).marking (i a)).origin.val) := by
  let n := fun a => ((q a).places (i a)).size
  have p := h.liftFin n
  have j := Num.finIndex Γ n
  have b := hi.liftFin n
  have t := p.tail _ b Sigma.snd j
  apply locate (h.places i hi).size
  exact (p.isReturn _ b _ t).congr fun a => congrArg bit (propext ((q a.1).origin_iff _ a.2))

theorem basePair (z : ∀ a, ((q a).marking (i a)).Z)
    (hz : Num Γ (fun a => (((q a).pairs (i a)).number (z a)).val)) :
    Num Γ (fun a => (((q a).pairs (i a)).number (((q a).marking (i a)).basePair (z a))).val) := by
  have c := h.cuts i hi
  have r := h.regions i hi
  have index := r.second (a := fun a => (q a).places (i a)) z hz
  have a := (c.read (fun a => (z a).2) index).1
  have t := c.locate _ a (fun a => ((q a).cuts (i a)).atlas.reachable (z a).2)
    (fun _ => 1) (Scan.Table.identity h.degree)
  exact r.pair (a := fun a => (q a).places (i a)) _ _ (h.origin i hi) t

variable (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
include hg

theorem residual (z y : ∀ a, (q a).Place (i a)) (hz : Num Γ (fun a => (z a).val))
    (hy : Num Γ (fun a => (y a).val)) :
    Scan.Table Γ (fun a => (q a).v.act ((q a).residual (i a) (z a) (g a) (y a))) := by
  have d := h.degree
  apply Word.congr (((h.tail i hi z hz).mul hg d).mul ((h.tail i hi y hy).inv d) d)
  intro a
  simp only [Family.residual,map_mul,map_inv]

theorem destination (z : ∀ a, (q a).Place (i a)) (hz : Num Γ (fun a => (z a).val)) :
    Num Γ (fun a => (((q a).marking (i a)).ρ.act (z a) (g a)).val) := by
  let n := fun a => ((q a).places (i a)).size
  have p := h.liftFin n
  have t := p.residual (fun a => i a.1) (hi.liftFin n) (fun a => g a.1) (hg.liftFin n)
    (fun a => z a.1) Sigma.snd (hz.liftFin n) (Num.finIndex Γ n)
  apply locate (h.places i hi).size
  exact (p.isReturn _ (hi.liftFin n) _ t).congr fun a =>
    congrArg bit (propext ((q a.1).residual_iff _ _ _ a.2))

theorem pairMove (z : ∀ a, ((q a).marking (i a)).Z)
    (hz : Num Γ (fun a => (((q a).pairs (i a)).number (z a)).val)) :
    Num Γ (fun a => (((q a).pairs (i a)).number (((q a).marking (i a)).pairs.act (z a) (g a))).val) := by
  have r := h.regions i hi
  have x := r.first (a := fun a => (q a).places (i a)) z hz
  have y := r.second (a := fun a => (q a).places (i a)) z hz
  have w := h.destination i hi g hg (fun a => (z a).1) x
  have t := h.residual i hi g hg (fun a => (z a).1)
    (fun a => ((q a).marking (i a)).ρ.act (z a).1 (g a)) x w
  have b := (h.cuts i hi).shift (fun a => (z a).2) y
    (fun a => ((q a).marking (i a)).c (z a).1 (g a)) t
  exact r.pair (a := fun a => (q a).places (i a)) _ _ w b

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
