import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Motions
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Prices
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Schreier
import Isomorphism.Enumeration.Chief.Columns.Feed

/-!
# Evaluating a mixed comparison from independent lifts

The independent lifts give the input matrices. The designated subgroup
and the coset representative place the answer in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header GI.RAM.ShortRead

namespace Terminal

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] {r : ∀ i, (z i).Row}

theorem Parsed.withLifts (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i)))
    (a : Indexed Γ (fun i => (z i).evalCell (r i) (g i)))
    (f : Lifts Γ (fun i => (z i).evalCell (r i) (g i))) :
    Word Γ (fun i => Pullback.reply ((z i).subAct (r i))
      ((z i).branch (r i) (g i)).answer) := by
  have p := h.prices g a.widths
  have t := h.shown.feed r h.row g hg f
  have ans := enumerationSolve (x := fun i => (z i).evalCell (r i) (g i))
    (fun i => (z i).u) (fun i => (z i).view) h.shown.data.degree t a.roster p
    (h.actualGens s g)
  exact ans.congr fun i => congrArg (Pullback.reply ((z i).subAct (r i)))
    ((z i).eval_eq (r i) (g i))

end Terminal

end GI.RAM.First.Quartic.Inflation.Affine
