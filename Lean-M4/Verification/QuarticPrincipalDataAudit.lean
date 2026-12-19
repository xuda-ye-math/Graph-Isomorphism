import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Roster
import Isomorphism.First.Quartic.Ordinary.LayerLoop.Bounded

/-!
# Audit of the active affine packet and suspended transcript compiler
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalData

open GI.RAM GI.RAM.Formula GI.RAM.Quartic
open GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

theorem readProjectors {α : Type} {Γ : Formula.Context α} {u : α → Principal.Source}
    (h : Word Γ (fun i => (u i).body)) :
    Word Γ (fun i => Elimination.rows (u i).N.coords.endomorphisms.tests
      ((u i).roster.map fun b => b.val.val)) :=
  (Fields.read h).roster

#print axioms Live.point_order
#print axioms Fields.degree
#print axioms Fields.gamma
#print axioms Fields.anchor
#print axioms readProjectors
#print axioms Layers.Source.NextWide.compileBounded
#print axioms Layers.Source.NextWide.compileRun

end GI.Verify.QuarticPrincipalData
