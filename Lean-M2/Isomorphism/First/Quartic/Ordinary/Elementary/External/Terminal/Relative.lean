import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Point
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Rendered
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Survey
import GIMachine.Quartic.Affine.Principal.Record
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Table

/-!
# A fourth-power table over a relative cover

The ambient composition-factor bound applies to the quotient. No bound
on the full group is included in the physical input. The same table
definition and its kernel property are used by both callers.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate

structure RelativePoint (d : ℕ) where
  hd : 5 ≤ d
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  C : M.Chief
  main : GI.CFSG.Factors
  y : M.VectorPair

attribute [instance] RelativePoint.prime RelativePoint.fin RelativePoint.eq

namespace RelativePoint

variable {d : ℕ} (z : RelativePoint d)

abbrev table := z.C.actualTable z.hd z.main
abbrev engine := z.table.engine
abbrev grid := z.engine.input z.y
abbrev job := Affine.Principal.zeroJob z.M
abbrev left := Elimination.row z.M.coords.tests z.y.source
abbrev right := Elimination.row z.M.coords.tests z.y.target

theorem fixed : z.M.action.left.ker ≤ z.table.plan.chart.labels.toPerm.ker :=
  z.C.actualTable_fixed z.hd z.main

end RelativePoint

structure RelativeShown {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, RelativePoint (d i)) : Prop where
  degree : Num Γ d
  scale : Num Γ (fun i => GI.Quartic.workScale (d i))
  data : Data Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).job)
  survey : ChiefScan.Survey Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).C)
  left : Word Γ (fun i => (z i).left)
  right : Word Γ (fun i => (z i).right)

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, RelativePoint (d i)}

theorem RelativeShown.pull (w : RelativeShown Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    RelativeShown Δ (fun b => z (e b)) :=
  ⟨w.degree.pull e a he,w.scale.pull e a he,w.data.pull e a he,w.survey.pull e a he,
    w.left.pull e a he,w.right.pull e a he⟩

theorem RelativeShown.reindex (w : RelativeShown Γ z) {β : Type} (e : β → α) :
    RelativeShown (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

/-- The input chart must be generated with the actual numbering and cell words. -/
def RelativeRenders : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, RelativePoint (d i)),
    RelativeShown Γ z → Rendered Γ (fun i => (z i).u) (fun i => (z i).M.gens) (fun i => (z i).grid)

theorem RelativeShown.packet (w : RelativeShown Γ z) (render : RelativeRenders) :
    Word Γ (fun i =>
      (TablePacket.display (z i).u (z i).M.gens (z i).grid).encode) :=
  (render z w).display w.data.degree w.data.perms

/-- Both consumers use the same chief point, even when there is no
composition bound for the group on the relative cover. -/
def RelativePoint.point {d : ℕ} (z : RelativePoint d) : Point d where
  hd := z.hd
  p := z.p
  P := z.P
  M := z.M
  m := z.m
  u := z.u
  view := z.view
  C := z.C
  main := z.main
  y := z.y

theorem Renders.relative (h : Renders) : RelativeRenders := by
  intro α Γ d z w
  exact h (fun i => (z i).point) ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
