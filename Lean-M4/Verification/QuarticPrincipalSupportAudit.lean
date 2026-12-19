import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Restricted

/-!
# Audit of support recovery and indexed comparison generation
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalSupport

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

theorem compare {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Word Γ (fun i => (u i).input))
    (a b : ∀ i, (u i).Index)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => (u i).comparison ((u i).roster.get (a i)) ((u i).roster.get (b i))) :=
  (Seen.read h).comparisonAt a b ha hb

#print axioms Fields.directions
#print axioms Fields.supported
#print axioms Fields.support
#print axioms Fields.localTables
#print axioms compare

end GI.Verify.QuarticPrincipalSupport
