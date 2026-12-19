import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.After

/-!
# Verification of the complete continuation after a successful sparse scan

This interface is parametric in the table machine, marked replies,
and exact scripts of the four ticket types.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalTail

open GI.RAM GI.RAM.Formula GI.Quartic GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

example {α : Type} {Γ : Formula.Context α} {u : α → Source} {w : ∀ i, (u i).Grid}
    (h : Word Γ (fun i => (u i).body)) (hw : Word Γ (fun i => (u i).matrix (w i)))
    (a : ∀ i, Delivery (u i)) (hs : ∀ i, (u i).Short (w i))
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T)
    (rate : ∀ i, (u i).a.t.rates = r)
    (actual : ∀ i, HEq (u i).a.S.tables (T (u i).a.d (u i).a.hd))
    (hd : Num Γ (fun i => (u i).a.d)) (hscale : Num Γ (fun i => GI.Enumeration.workScale (u i).a.d))
    (hf : ∀ i, (u i).ShortValid) (hv : ∀ i, (u i).Valid (w i)) :
    Layers.Plays Γ (fun i => (a i).trace ((u i).tail (some (w i))))
      (fun i => (a i).output ((u i).tail (some (w i)))) :=
  Cells.playTail ⟨Fields.read h,hw⟩ a hs good rate actual hd hscale hf hv

#print axioms Source.top_simulation
#print axioms Source.fits_request
#print axioms Fields.playProbe
#print axioms Fields.playChart
#print axioms Cells.playPending
#print axioms Cells.playTail

end GI.Verify.QuarticPrincipalTail
