import GIReduce.Bound.Prime.Supersolvable

/-!
# Charging the scalar refinement

At most a degree-polynomial number of trial closures accompanies
each ordinary search probe. The reserve for the paired comparison
still suffices for the extra normal lists. Every encoded trial uses
permutations on the original degree.
-/

namespace GI.Faithful.TopQuestion

open GI.Bound GI.Tables GI.Faithful.Layer

variable {d N e : ℕ} (t : TopQuestion d)

def trialCap :=
  t.J.degree^2 + t.J.degree^2 * (t.J.degree+1) +
    t.J.cover.generators.length * (t.J.degree^2 * (t.J.degree+1))

theorem covers_trials (B : Slice t.J) : B.trials.length ≤ t.trialCap := by
  rw [B.trials_length]
  have he := Nat.mul_le_mul_right (t.J.degree+1) B.length
  exact Nat.add_le_add (Nat.add_le_add B.length he) (Nat.mul_le_mul_left _ he)

theorem trial_bound : t.trialCap ≤ t.measure^5 := by
  have hd := t.degree_le
  have hg := t.relation_bound 1
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hs := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hp := Size.mul hs (Size.one (by omega : t.J.degree+1 ≤ t.measure))
  exact Size.add h₂ (Size.plus h₂ hs hp)
    (Size.mul (Size.one (by omega : t.J.cover.generators.length ≤ t.measure)) hp)

def trialBits (B : Slice t.J) :=
  (Codec.permutation t.J.degree).list.put (B.trials.map t.J.cover.group.subtype)

theorem trial_bits (B : Slice t.J) : (t.trialBits B).length ≤ t.measure^8 := by
  have hd := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  exact Size.list (k := 5) (m := 2) _ _ h₂
    (by rw [List.length_map]; exact (t.covers_trials B).trans t.trial_bound)
    (by decide) (fun _ _ => Size.permutation (by omega) _)

variable (h : t.measure ≤ N)

def refinedWork := (t.refined h).data.probes *
  (Fixed.AtomSearch.units t.J.degree + t.trialCap + 1) + (t.refined h).data.levels

theorem refined_bound : t.refinedWork h ≤ (allowance d N)^6 := by
  have hn := Layer.min t h
  have h₂ : 2 ≤ allowance d N := by omega
  obtain ⟨hl,hp⟩ := search_count t h (t.refined h).data
  have hc : t.trialCap ≤ allowance d N := (Size.up
    ((by decide : 2 ≤ 16).trans t.min_measure) t.trial_bound (by decide)).trans (Layer.base t h)
  exact Size.plus h₂ (Size.mul (Size.one hp) (Size.plus h₂
    (Size.plus h₂ (atom_units t h) (Size.one hc))
    (Size.one (by omega : 1 ≤ allowance d N)))) (Size.one hl)

variable {r : (t.lastQuestion h).Reply} (hr : (t.lastQuestion h).Exact r)

def refinedRounds := t.refinedWork h +
    ((t.lastQuestion h).terminalVisits (N^26) + (t.unwind (t.refined h).data hr).data.visits) + 4

theorem refined_rounds : t.refinedRounds h hr ≤ ((allowance d N)^2)^6 := by
  have hn := Layer.min t h
  have h₂ : 2 ≤ allowance d N := by omega
  have hl := (search_count t h (t.refined h).data).1
  have ht := (t.lastQuestion h).terminalVisits_bound (t.last_size h)
  have hv := t.unwind_visits (t.refined h).data hr
  rw [Nat.mul_comm 6 t.q,pow_mul] at hv
  have hu := hv.trans (Size.mul (Size.one hl) (Nat.pow_le_pow_left (stages_count t h) 6))
  rw [← pow_mul]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (t.refined_bound h) (Size.plus h₂ ht hu))
    (Size.one (by omega : 4 ≤ allowance d N))) (by decide)

def refinedFee (e : ℕ) := SmallWork.full ((allowance d N)^2) e (t.refinedRounds h hr)

theorem refined_price :
    t.refinedFee h hr e ≤ (Layer.charge e).eval (Scales.mk d).F N := by
  have hn := Layer.min t h
  apply le_trans (SmallWork.full_bound (hn.trans (Nat.le_self_pow (by decide) _))
    e (t.refined_rounds h hr))
  rw [← pow_mul,allowance,projectedCap,mul_pow,← pow_mul]
  exact le_rfl

def solveSuper (hs : Supersolvable t.J.cover.denote) (e : ℕ) :=
  (t.bySupersolvable h hs,t.refinedFee h (t.lastQuestion h).listed_good.1 e)

theorem super_solution (hs : Supersolvable t.J.cover.denote) (e : ℕ) :
    t.Good (t.solveSuper h hs e).1 ∧
    (t.solveSuper h hs e).2 ≤ (Layer.charge e).eval (Scales.mk d).F N :=
  ⟨t.supersolvable_good h hs,t.refined_price h _⟩

end GI.Faithful.TopQuestion
