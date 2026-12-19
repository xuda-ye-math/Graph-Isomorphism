import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Request

/-!
# Audit of the normalized request given the cells, top answer and probe
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalRequest

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open GI.Quartic.Large.Linear

theorem encoded {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Word Γ (fun i => (u i).body))
    (hw : Word Γ (fun i => (u i).matrix (w i)))
    (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i))
    (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i))) :
    Word Γ (fun i => (u i).chartWord (b i) ((u i).normalized (v i))) :=
  Cells.request ⟨Fields.read h,hw⟩ t ht v hv b hb

#print axioms Fields.invisible
#print axioms Cells.packed
#print axioms Cells.allowed
#print axioms Cells.restored
#print axioms encoded

end GI.Verify.QuarticPrincipalRequest
