import GITheory.FPT.Classification
import GIReduce.Abelian.Types.Ordinary.Quartic.Inputs
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Funding
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Homogeneous

/-!
# Closing the active equations from operations on vector covers

One search, terminal procedure and synchronized attachment at the root
suffice for all ordinary descendants. Their addresses include the
initial comparison and probe and every block reached by a split.
No register, return map or degree-dependent tariff is supplied here.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {hd : 5 ≤ d} {q : Rules}

namespace Prepared

structure Steps (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (find : Monomial) where
  search : Search R t e find
  terminal : Terminal R t e
  attach : AttachmentActions R t e hd k (fullAttachments R t e)

def inputs (S : Core t hd k) (h : Bounds t e (lateTable t) (Top.rules t.rates))
    (ha : 126 ≤ t.a) (grant : Reserve.Grants t find q j) (steps : Steps R t e hd k find) :
    Inputs R t e hd k (fullAttachments R t e) :=
  Inputs.ofVectors _ S h.paths ha (h.late j)
    (homogeneous S h.paths grant steps.search steps.terminal) steps.attach

end Prepared

namespace Model

variable (base : Raised.Plan) (k : ℕ) (find : Monomial) (r : Rates)
    (main : GI.CFSG.Factors)

abbrev Procedures :=
  let b := funded base k find r
  ∀ d (hd : 5 ≤ d) {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
    Prepared.Steps R (plan b k) (width b k) hd k find

def actions (get : Procedures base k find r) :
    let b := funded base k find r
    ∀ d (hd : 5 ≤ d), Active (plan b k) (width b k) hd k :=
  let b := funded base k find r
  fun d hd => Inputs.active (fun R => fullAttachments R (plan b k) (width b k))
    fun R he hm => Prepared.inputs (core b k main hd) (bounds b k) (enough b k)
      (grants base k find r _) (get d hd R he hm)

end Model
end GI.Faithful.Ordinary.Frame.Quartic
