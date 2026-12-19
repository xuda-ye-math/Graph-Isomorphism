import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.SparseHead

/-!
# Verification of replay for the complete marked sparse scan

The only input word is the active linear branch. The delivery parameter
links each comparison to its component reply and its exact message.
No shortening or column-selection algorithm is supplied separately.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalSparse

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

example {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Word Γ (fun i => (u i).input)) (d : ∀ i, Delivery (u i).toSource) :
    Layers.Plays Γ (fun i => (d i).trace (u i).headStage)
      (fun i => (u i).resultPacket ((d i).result (u i).headStage)) :=
  (Seen.read h).playHead d

#print axioms Seen.playCell
#print axioms Origin.head_split
#print axioms Cells.ready
#print axioms Record.representative
#print axioms Repair.cells
#print axioms Seen.playHead

end GI.Verify.QuarticPrincipalSparse
