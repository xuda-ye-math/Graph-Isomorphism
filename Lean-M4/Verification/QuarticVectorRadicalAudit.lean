import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Compute

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorRadicalAudit

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

theorem visible_services : Centralizes ∧ Computes := ⟨centralizes,computes⟩

#print axioms Orbit.Given.kernel
#print axioms Step.solvable
#print axioms Input.result
#print axioms visible_services

end GI.Verification.QuarticVectorRadicalAudit
