import GIMachine.Quartic.Affine.Height.Enumerate.Result
import GIMachine.Quartic.Affine.Height.Controls.Result
import Isomorphism.Quartic.Affine.Height.Rates.Result

/-!
# The three operations of the physical height computation

The enumeration, pricing tests and selection controls use the same
ordered model. They are fixed before any frame is supplied.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.First.Quartic.Inflation.Affine.Height

theorem heightOperations : GI.RAM.First.Quartic.Inflation.Affine.Height.Operations := ⟨enumerates,rates,checks⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers
