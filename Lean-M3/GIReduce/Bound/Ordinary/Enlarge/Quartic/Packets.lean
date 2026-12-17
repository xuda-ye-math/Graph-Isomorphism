import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Assembly
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Cyclic
import GIReduce.Vector.Homogeneous.Quartic.Attachment.Action

/-!
# Synchronized returns and the remaining large-index dialogues

The split calls the preliminary comparison on the full block stabilizer.
Its two-copy allowance follows from the mass bound on the parent vector.
Only a terminal group with large cyclic index can issue a short request.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables GI.Vector.Homogeneous

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {r : Rates} {hd : 5 ≤ d} {q : Rules}

namespace Threshold

theorem request_large (S : Core t hd k) (budget : Mixed.Budget t e)
    (permit : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (packet : Large R t e r)
    {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (C : Split.Cyclic A.top.ker d u) (l : A.LiftList C)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile) (y : N.VectorPair) (f : R.ShortAnswers t.rules)
    (z : R.Request t.rules)
    (hz : z ∈ (install S budget permit packet N A C l hn hr path y).body.requests f) :
    (vectorSize t j)^12 < (A.cyclicGroup C).index := by
  by_cases h : representatives l.gens (vectorSize t j) = []
  · exact (empty l.gens h).trans_eq l.index_eq
  rw [install,dite_eq_right h] at hz
  exact False.elim (List.not_mem_nil hz)

end Threshold

theorem FullAttachment.copies_at_root (a : FullAttachment R t e) :
    GI.Abelian.Preliminary.total a.weights ≤ 2 * R.maxLog :=
  a.mass_eq.le.trans a.parent.localMass

def Prepared.combine (S : Core t hd k) (h : Bounds t e (lateTable t) q)
    (ha : 126 ≤ t.a) (permit : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (search : Prepared.Search R t e find) (packet : Threshold.Large R t e r) :
    Prepared.Steps R t e hd k find where
  search := search
  terminal := Threshold.install S h.paths permit packet
  attach := FullAttachment.actions R S h ha FullAttachment.copies_at_root

namespace Model

variable (base : Raised.Plan) (k : ℕ) (find : Monomial) (r : Rates)

abbrev Packets :=
  let b := funded base k find r
  ∀ d, 5 ≤ d → ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
    Threshold.Large R (plan b k) (width b k) r

def fromPackets (main : GI.CFSG.Factors)
    (search : ∀ {d : ℕ}, 5 ≤ d → ∀ {j : Internal d} (R : Frame j),
      let b := funded base k find r
      Prepared.Search R (plan b k) (width b k) find)
    (packet : Packets base k find r) :
    let b := funded base k find r
    ∀ d (hd : 5 ≤ d), Active (plan b k) (width b k) hd k :=
  let b := funded base k find r
  actions base k find r main fun d hd {_} R he hm =>
    Prepared.combine (core b k main hd) (bounds b k) (enough b k)
      (grants base k find r _).permitted (search hd R) (packet d hd R he hm)

end Model
end GI.Faithful.Ordinary.Frame.Quartic
