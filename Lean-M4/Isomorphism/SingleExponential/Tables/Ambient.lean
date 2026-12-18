import Isomorphism.SingleExponential.Tables.Projected
import GIReduce.Table.SingleExponential.Transport

/-!
# Prices for the executed ambient table link

The same channel used by the RAM replay includes the complete fanout
of the lifted dialogue. The size premises refer to its larger cover.
-/

namespace GI.Quartic.TableRAM.Lifted.Link

open GI.SingleExponential GI.SingleExponential.Table GI.Vector.Homogeneous.Terminal
open GI.Bound

variable (x : GI.Quartic.TableRAM.Lifted.Link)
    (hn : 2 ≤ x.n) (ht : x.T.gens.length ≤ x.n^12)
    (m : Monomial) (hs : x.m ≤ m.eval (GI.SingleExponential.requestScale x.d) x.n)

include hn ht hs

theorem pricedAtRequest :
    Query.Within (fun u => u.val.measure x.T) x.f x.task
      ((liftedRates (Row.Enumeration.publicRates 0) m).limits (Scales.mk x.d) x.n) :=
  transport_priced x.R x.T x.i x.inner.task.body
    (provider_priced x.main 0 x.hd x.R (x.μ.comp x.i) x.t (Nat.le_add_right _ _)
      x.hg x.hv x.size) hn ht m hs x.f

theorem pricedAtWork :
    Query.Within (fun u => u.val.measure x.T) x.f x.task
      (GI.SingleExponential.limits (liftedRates (Row.Enumeration.publicRates 0) m).mixed x.d x.n) :=
  transport_metered x.R x.T x.i x.inner.task.body
    (provider_priced x.main 0 x.hd x.R (x.μ.comp x.i) x.t (Nat.le_add_right _ _)
      x.hg x.hv x.size) hn ht m hs x.f x.hd

end GI.Quartic.TableRAM.Lifted.Link
