import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Packets
import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Search

/-!
# The computed cyclic-or-split search at every reached vector

The original generator list and the denominator calculation are
included in the reserve. The only supplied operation is a relative
dialogue on the large-index cyclic branch.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables GI.Vector.Homogeneous

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}

def Prepared.algorithm (hd : 5 ≤ d) : Prepared.Search R t e Relative.corePrice :=
  fun _ A hn hr _ => ⟨A.findCore,A.findCoreCost,A.findCore_priced hd hn hr⟩

namespace Model

variable (base : Raised.Plan) (k : ℕ) (r : Rates)
    (main : GI.CFSG.Factors)

def effective (packet : Packets base k Relative.corePrice r) :
    let b := funded base k Relative.corePrice r
    ∀ d (hd : 5 ≤ d), Active (plan b k) (width b k) hd k :=
  fromPackets base k Relative.corePrice r main (fun {_} hd {_} _ => Prepared.algorithm hd) packet

end Model
end GI.Faithful.Ordinary.Frame.Quartic
