import GIReduce.Bound.Quartic.Exact.Funding.Residual

/-!
# One quartic charge per hard residual

The additional work pays for a physical computation on the initial
frame. It is independent of the number of subsequent visits. The
single-request restrictions, order of requests and response stay fixed.
-/

namespace GI.Quartic.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary

def prepaid (p : Rules) : Rules :=
  {p with prices := {p.prices with work := p.prices.work.plus ⟨1,0⟩}}

variable {p : Rules} {d : ℕ} {hd : 5 ≤ d} {j : Internal d} (F : Frame j)

def prelabel (z : F.Request p) : F.Request (prepaid p) :=
  ⟨z.val,z.property.bits,z.property.top,z.property.degree,z.property.index⟩

theorem original (h : F.Hard hd (prepaid p)) : F.Hard hd p := ⟨h.blocked,h.tooLarge⟩

variable (A : Ordinary.Exact.Residual p d hd)

def prefund : Ordinary.Exact.Residual (prepaid p) d hd where
  expand j F he hh :=
    .charge (workScale d) (Query.reindex (prelabel F) (A.expand j F he (original F hh)))

theorem prefund_correct (ha : A.Correct) : (prefund A).Correct := by
  intro j F he hh f hf
  let q := A.expand j F he (original F hh)
  have run := Query.reindex_run (prelabel F) f q
  have trace := Query.reindex_requests (prelabel F) f q
  exact run.symm ▸ ha j F he (original F hh) (fun z => f (prelabel F z))
    (fun z hz => hf (prelabel F z) (trace.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem prefund_cost (he : F.Exact) (hh : F.Hard hd (prepaid p))
    (f : ∀ z : F.Request (prepaid p), z.val.Reply) :
    ((prefund A).expand j F he hh).localCost f =
      (A.expand j F he (original F hh)).localCost (fun z => f (prelabel F z)) + workScale d :=
  (congrArg (workScale d + ·)
    (Query.reindex_cost (prelabel F) f (A.expand j F he (original F hh)))).trans (Nat.add_comm _ _)

theorem prefund_priced (ha : Public A) : Public (prefund A) := by
  intro j F he hh f
  have v := Query.reindex_within (prelabel F) f (bits := fun z => z.val.measure)
    (ha j F he (original F hh) (fun z => f (prelabel F z)))
  refine ⟨?_,v.2⟩
  rw [prefund_cost]
  have h := Monomial.plus_eval p.prices.work ⟨1,0⟩ (work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure)
  have unit : (Monomial.mk 1 0).eval (workScale d) j.measure = workScale d := by
    simp [Monomial.eval]
  rw [unit] at h
  exact (Nat.add_le_add (ha j F he (original F hh) (fun z => f (prelabel F z))).1 le_rfl).trans h

end GI.Quartic.Exact.Funding
