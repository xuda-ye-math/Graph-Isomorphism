import GIReduce.Bound.Height.Initial.Scale
import GITheory.FPT.Classification
import GITheory.FPT.Local
import GITheory.FPT.Scale
import GIReduce.Bound.Height.Initial.Ordinary

/-!
# Independent checks of the initial height and tree bounds

The frame is arbitrary. The two group-theoretic hypotheses appear only
where the section height bound is used. No analytic size is supplied as
an input to the tree, the record or the current-top trace.
-/

namespace GI.Verify.InitialHeight

open GI.Height GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Bound GI.Bound.CurrentTop

set_option exponentiation.threshold 1024

variable {d N : ℕ} {j : Internal d} (F : Frame j) {t : TaskTree}

example (a : Fin F.m) : IsSection (Equiv.Perm (Fin j.degree)) (F.Part a) :=
  F.part_perm_section a

example : 2 ^ (∑ i, mass (F.Part i)) ≤ Nat.card j.cover.denote ∧
    (∑ i, mass (F.Part i)) ≤ j.measure ^ 2 :=
  ⟨F.taskMass_power,F.taskMass_measure⟩

example (p : Monomial) (T : ℕ) :
    p.eval T (N ^ (HeightScale.power)) = (Monomial.mk p.param (HeightScale.power * p.size)).eval T N :=
  HeightScale.exact_eval p T N

example : d + 2 + Nat.clog 2 (N ^ (HeightScale.power)) ≤ (d + 2 + Nat.clog 2 N) ^ GI.Bound.HeightScale.logPower :=
  HeightScale.parameter_power d N

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include main estimates

example : F.taskPotential ≤ (((2 ^ 564 * GI.CFSG.Scale.cube + 2) * (Nat.log 2 j.measure + 1) : ℕ) : ℝ) :=
  F.taskPotential_bound main estimates j.degree_le_measure

example : F.taskLabel.rank + 1 ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 j.measure :=
  F.taskLabel_rank main estimates

variable (hv : t.Valid) (hm : t.mass = (F.taskMass : ℝ)) (hl : t.label = F.taskLabel)

include hv hm hl

example : Initial t (j.measure ^ (HeightScale.power)) :=
  F.initial_measure main estimates hv hm hl

example (hn : j.measure ≤ N) : t.nodes ≤ N ^ (GI.Bound.HeightScale.countPower) ∧ t.charge ≤ (N : ℝ) ^ (GI.Bound.HeightScale.countPower) ∧
    ∀ m, t.HasMass m → m ≤ (N : ℝ) ^ (GI.Bound.HeightScale.countPower) :=
  (F.initial_of_measure main estimates hn hv hm hl).original_count

example {x y : Record} {W : ℕ} (hr : Record.Reaches t W x y) :
    y.parts.sum ≤ W * j.measure ^ (GI.Bound.HeightScale.degreePower) :=
  F.local_degree_measure main estimates hv hm hl hr

example {x y : Record} {W T : ℕ} {p : Monomial} (hr : Record.Reaches t W x y)
    (hw : W ≤ p.eval T j.measure) :
    y.parts.sum ≤ (Monomial.mk p.param (p.size + GI.Bound.HeightScale.degreePower)).eval T j.measure :=
  Record.original_polynomial (F.initial_measure main estimates hv hm hl) hr hw

example {p : Monomial} {l m u : ℕ} {y : Label}
    (h : Trace p d j.measure t.label 0 y l)
    (hu : u + 1 ≤ p.eval (Scales.mk d).P j.measure)
    (terminal : m ≤ l + 64 * eta d * Nat.clog 2 (u + 1)) :
    m ≤ (d + 2 + Nat.clog 2 j.measure) ^ (GI.Bound.HeightScale.logPower + exponent p) :=
  original_index_bound h (F.initial_measure main estimates hv hm hl) hu terminal

#print axioms Frame.part_perm_section
#print axioms Frame.taskMass_power
#print axioms Frame.taskMass_measure
#print axioms HeightScale.exact_eval
#print axioms HeightScale.parameter_power
#print axioms HeightScale.log_eval
#print axioms HeightScale.allowance
#print axioms Frame.taskPotential_bound
#print axioms Frame.taskPotential_scaled
#print axioms Frame.initial_of_degree
#print axioms Frame.initial_measure
#print axioms Frame.taskLabel_path
#print axioms Frame.count_measure
#print axioms Frame.local_degree_measure
#print axioms Initial.original_rank
#print axioms Record.original_polynomial
#print axioms CurrentTop.original_order_bound
#print axioms CurrentTop.original_index_bound

end GI.Verify.InitialHeight
