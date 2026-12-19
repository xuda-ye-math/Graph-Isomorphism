import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Probe

/-!
# Audit of the regular vector request
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalProbe

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

theorem query {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Word Γ (fun i => (u i).input)) :
    Word Γ (fun i => (u i).probe ((u i).task.principalAnchor (u i).x.F)) :=
  (Seen.read h).data.anchorProbe

#print axioms GI.RAM.Quartic.Operators.regularAction
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Data.probeData
#print axioms Fields.probeTables
#print axioms query

end GI.Verify.QuarticPrincipalProbe
