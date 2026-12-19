import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Checked

/-!
# Verification of top packets and the exact marked continuation
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalPull

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

theorem encoded {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Word Γ (fun i => (u i).body))
    (hw : Word Γ (fun i => (u i).matrix (w i)))
    (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i))
    (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))
    (f : ∀ i, (u i).Service)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype
      (f i (.preliminary ((u i).normalized (v i)),b i)))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N
      ((u i).shortened (((u i).pending (w i) (t i) (b i)).run (f i)))) := by
  have h₁ := Cells.conclusion ⟨Fields.read h,hw⟩ t ht v hv b hb
    (fun i => f i (.preliminary ((u i).normalized (v i)),b i)) hc
  apply h₁.congr
  intro i
  rw [(u i).pending_some (w i) (t i) (b i) (v i) (hv i)]
  rfl

#print axioms Response.pulledVia
#print axioms Fields.shorten
#print axioms Source.pending_none
#print axioms Source.pending_some
#print axioms Cells.checkedPacket
#print axioms encoded

end GI.Verify.QuarticPrincipalPull
