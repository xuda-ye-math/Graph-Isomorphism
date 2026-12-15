import GIMachine.Quartic.Affine.Height.Rates.Assembly
import GIMachine.Quartic.Affine.Height.Trials.Result
import GIMachine.Quartic.Affine.Height.Profiles.Result
import Isomorphism.First.Quartic.Ordinary.Order.Width

/-!
# Height prices on a measured permutation target

The order is the binary product of the stabilizer-chain factors.
Both recognition tests run on the measured target action, using
the original image ordering of the source generators.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open GI.Quartic.Large.Linear.Engine.Order (binary_order)

theorem rates : Rates :=
  rates_of binary_order (trials binary_order) profiles

end GI.RAM.First.Quartic.Inflation.Affine.Height
