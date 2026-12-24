import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Mapped

/-!
# Reading the motion of an original subgroup element in the evaluation cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
include h s hu

attribute [local irreducible] Point.mappedWord Frame.Chief.AtomRow.outer Frame.Chief.AtomRow.baseValue

omit s in
theorem memberOuter (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    Sites Γ z r (fun i => ((z i).mappedWord (r i) (g i) (u i)).val.outer (a i)) :=
  Spectral.At.congr (h.moved u hu a ha) (fun i =>
    congrArg (fun p : Equiv.Perm _ => p (a i)) ((z i).mapped_outer (r i) (g i) (u i)).symm)

theorem memberBase (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalAt Γ z r a
      (fun i => ((z i).mappedWord (r i) (g i) (u i)).val.base (a i)) :=
  Spectral.At.congr (h.baseAt s u hu a ha) (fun i => ((z i).mapped_base (r i) (g i) (u i) (a i)).symm)


end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
