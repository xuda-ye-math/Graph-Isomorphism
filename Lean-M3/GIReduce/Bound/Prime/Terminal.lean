import GITheory.Bound.Prime.Flag
import GITheory.Bound.Prime.Nilpotent
import GIReduce.Bound.Prime.Cost

/-!
# Terminal questions after the scalar refinement

The unresolved normal subgroup has no quotient of prime order by
an ambient-normal subgroup. In particular no supersolvable local
quotient reaches the residual algorithm.
-/

namespace GI.Faithful

open GI.Faithful.Layer

variable {d k N cap : ℕ}

theorem Layer.Barrier.not_supersolvable {J : TopBase d} (w : Barrier J cap) (hw : w.NoPrime) :
    ¬ Supersolvable J.cover.denote := by
  intro hs
  obtain ⟨M,hm,hl,hh,hp⟩ := PrimeStep.upper_prime J.cover.project J.cover.project_surjective
    hs w.strict J.cover.ker_project.le
  exact hw M hm hl hh hp

namespace TopQuestion

variable (t : TopQuestion d) (h : BeyondPowers k N t) (he : t.J.cyclicLifts = [])

abbrev refinedLast := t.lastQuestion h.1.1.1.1

include he in
theorem refined_small : SmallIndex k (N^26) (t.refinedLast h) :=
  t.segment_small _ _ h.1.1.1 he

theorem refined_empty : (t.refinedLast h).J.cyclicLifts = [] := rfl

variable (hf : (t.refinedLast h).tryTerminal (N^26) = none)

include he hf in
theorem refined_failed : BeyondPowers k (N^26) (t.refinedLast h) :=
  (t.refinedLast h).tryTerminal_failed hf (t.refined_small h he) (t.refined_empty h) h.1.1.2.2

def primeBarrier : Barrier (t.refinedLast h).J (projectedCap d (N^26)) :=
  let A := t.refined h.1.1.1.1
  A.data.barrier A.data.ascending (by
    intro ht
    have hu : (t.refinedLast h).J.order = 1 := by
      rw [TopBase.order_eq]
      change Nat.card (t.J.cover.group ⧸ A.data.last.group) = 1
      rw [← Subgroup.index_eq_card,ht,Subgroup.index_top]
    have hl := (t.refined_failed h he hf).1.2.1
    have hm := (t.refinedLast h).min_measure.trans
      ((t.refinedLast h).size_cap (t.refined_small h he).1)
    omega)

theorem primeBarrier_stable : (t.primeBarrier h he hf).NoPrime :=
  (t.refined h.1.1.1.1).stable _ _

include hf in
theorem failure_not_super : ¬ Supersolvable t.J.cover.denote := by
  intro hs
  have hl := t.listed_last h.1.1.1.1 hs
  change (t.refinedLast h).tryTerminal (N^26) = some _ at hl
  rw [hf] at hl
  contradiction

end TopQuestion
end GI.Faithful
