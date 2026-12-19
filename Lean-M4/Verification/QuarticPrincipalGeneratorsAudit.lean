import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Generators

/-!
# Audit of the principal chart and its synchronized generators
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalGenerators

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

theorem generators {α : Type} {Γ : Formula.Context α} {u : α → Source}
    (h : Word Γ (fun i => (u i).body)) (b : ∀ i, (u i).Probe) :
    Word Γ (fun i => (u i).rowCodec.list.put
      ((u i).basis.map ((u i).fullRow (b i)))) :=
  (Fields.read h).generatorRows b

#print axioms Fields.tags
#print axioms Fields.oldPoints
#print axioms Signal.permutation
#print axioms Signal.labels
#print axioms Fields.owners
#print axioms Fields.roots
#print axioms generators

end GI.Verify.QuarticPrincipalGenerators
