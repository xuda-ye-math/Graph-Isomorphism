import GITheory.Bound.Prime.Series
import GIReduce.Bound.Prime.Search
import GIReduce.Bound.Layers.Ledger

/-!
# Unconditional projection for supersolvable local quotients

The refined search cannot end at a large layer when every chief
factor of the local quotient has prime order. Its terminal quotient
is trivial, so the only remaining comparison there is on the outer
permutations. No logarithmic order assumption is needed.
-/

namespace GI.Faithful

variable {d N cap : ℕ}

namespace Layer.Refined

variable {J : TopBase d} (A : Refined cap (.start J))

theorem complete (hs : Supersolvable J.cover.denote) : A.data.last.group = ⊤ := by
  by_contra hn
  let w := A.data.barrier A.data.ascending hn
  let U : Subgroup J.cover.group := w.upper.group
  have : U.Normal := w.upper.normal
  have hu : A.data.last.group < U := w.strict
  have hk : J.cover.project.ker ≤ A.data.last.group :=
    J.cover.ker_project.le.trans A.data.ascending
  obtain ⟨M,hm,hl,hh,hp⟩ :=
    PrimeStep.upper_prime J.cover.project J.cover.project_surjective hs hu hk
  exact (A.stable A.data.ascending hn) M hm hl hh hp

end Layer.Refined

namespace TopQuestion

open GI.Faithful.Layer

variable (t : TopQuestion d) (h : t.measure ≤ N)

def refined : Refined (allowance d N) (.start t.J) :=
  Refined.build _ (by have := t.degree_le.trans (Layer.large t h); omega) _

abbrev lastQuestion := t.terminal (t.refined h).data

theorem last_size : (t.lastQuestion h).measure ≤ N^26 :=
  (t.segment_measure _ _).trans (Nat.pow_le_pow_left h _)

theorem last_order (hs : Supersolvable t.J.cover.denote) :
    (t.lastQuestion h).J.order = 1 := by
  rw [TopBase.order_eq]
  change Nat.card (t.J.cover.group ⧸ (t.refined h).data.last.group) = 1
  rw [← Subgroup.index_eq_card,(t.refined h).complete hs,Subgroup.index_top]

theorem listed_last (hs : Supersolvable t.J.cover.denote) :
    (t.lastQuestion h).tryTerminal (N^26) = some (t.lastQuestion h).listed := by
  have hm := Layer.min t h
  rw [tryTerminal,ite_eq_left]
  rw [t.last_order h hs]
  exact (by decide : 1 ≤ 16).trans hm

def bySupersolvable (_ : Supersolvable t.J.cover.denote) : t.Reply :=
  t.finishPairs (t.unwind (t.refined h).data (t.lastQuestion h).listed_good.1).data

theorem supersolvable_good (hs : Supersolvable t.J.cover.denote) :
    t.Good (t.bySupersolvable h hs) :=
  t.unwind_good _ (t.lastQuestion h).listed_good.1

theorem supersolvable_points (hs : Supersolvable t.J.cover.denote) :
    (t.lastQuestion h).anchors.points.length = t.points + t.q := by
  rw [space_length,space_card,t.last_order h hs,mul_one]
  rfl

end TopQuestion
end GI.Faithful
