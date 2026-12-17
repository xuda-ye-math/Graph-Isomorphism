import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Parsed
import Isomorphism.Enumeration.Chief.Rows.Large

/-!
# Reading the row directly from the chief survey
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

theorem Shown.parsed (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val)) : Parsed Γ z r := by
  refine ⟨w,hr,?_,?_⟩
  · intro β Δ e inc a ha
    have h := w.pull e inc.port inc.value
    exact h.layers.activeLarge (fun i => (z (e i)).hd) h.degree h.scale
      (fun i => (z (e i)).main) (fun i => r (e i)) (hr.weaken inc) a ha
  intro β Δ e inc a ha hl
  have h := w.pull e inc.port inc.value
  have n := h.layers.letterCount a ha h.degree h.scale (fun i => (z (e i)).main) hl
  refine ⟨n,?_⟩
  intro j
  let m := fun i => (z (e i)).C.letterCount (a i) (z (e i)).main (hl i)
  apply SetWord.make n
  exact (h.layers.liftFin m).retained (fun i => (z (e i.1)).hd) (h.degree.liftFin m)
    (h.scale.liftFin m) (fun i => (z (e i.1)).main) (fun i => r (e i.1))
    ((hr.weaken inc).liftFin m) (fun i => a i.1) (ha.liftFin m) (fun i => hl i.1)
    (fun _ => j) (Num.const _ j.val) Sigma.snd (Num.finIndex _ _)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

