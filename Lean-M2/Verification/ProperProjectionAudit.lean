import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GITheory.FPT.Local
import GITheory.Bound.Pass.CurrentTop
import GITheory.Group.Height.Proper.Classified
import GITheory.Group.Height.Proper.Minimal

/-!
# Independent check of the charged proper-projection step

Unpack the normal subgroup, kernel action, price witnesses and outer
height estimate. The group-order comparison and potential loss are
conclusions. The classification assumption is only used for the
order comparison and the nonalternating type II height comparison.
-/

namespace GI.Verification.ProperProjectionAudit

open GI.Height GI.Height.Proper GI.Simple Function

variable {P I T H : Type} [Group P] [Finite P] [Finite I]
  [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [Group H] [Finite H]
  {F : Subgroup P} [F.Normal] {A : Subgroup P} {j : ℕ}

omit [Group.IsPerfect T] in
theorem growth {E : Type} [Field E] [Finite E] (u : E → T)
    (hi : Injective u) (ha : ∀ x y, u (x+y) = u x * u y)
    (hs : ∀ c : Eˣ, ∃ d, ∀ x, d * u x = u ((c:E)^2 * x) * d)
    {b : ℕ} (h : Nat.card T ≤ Nat.card E ^ b) :
    ∃ xs : List T, Subgroup.closure {g | g ∈ xs} = ⊤ ∧ 3 * xs.length ≤ 6+5*b := by
  obtain ⟨s⟩ := Seed.exists_seed (T := T) (F := E) ⟨u,hi,ha,hs⟩
  exact s.generators_sharp h

theorem step
    (models : GI.CFSG.Factors)
    (outer : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ∃ e : ℕ, e^2 ≤ 256 * max GI.CFSG.Scale.floor (volume S) ∧
        ∀ U : Subgroup (Outer S), height U ≤ e)
    (p : I → F →* T)
    (onto : ∀ i, Surjective (p i))
    (sep : ∀ x, (∀ i, p i x = 1) → x = 1)
    (dist : Injective (fun i => (p i).ker))
    (tr : ∀ i k, ∃ g : P, ∀ x : F, p k (MulAut.conjNormal g x) = 1 ↔ p i x = 1)
    (hc : Subgroup.centralizer (F : Set P) = ⊥)
    (hfirst : TypeI T ∨ ¬ 5 ≤ letters T)
    (hprice : price T ≤ j+1)
    (hu : height (P ⧸ F) ≤ j)
    (hp : ∀ i, ∃ (D : Subgroup P) (_ : D.Normal), height (P ⧸ D) ≤ j+1-price T ∧
      ∀ g ∈ D, (∀ x, p i x = 1 → p i (MulAut.conjNormal g x) = 1) ∧
        (TypeI T → ∃ t, ∀ x, p i (MulAut.conjNormal g x) = t * p i x * t⁻¹))
    (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A)
    (hj : j+1 ≤ height H) (hsection : IsSection H P) :
    mass P ≤ 20480 * Nat.card I * mass T ∧
      ((height A : ℝ) + Real.logb 2 (mass A) ≤
        (height H : ℝ) + Real.logb 2 (mass H) - 1 / 2^15) := by
  have r : Row p := ⟨onto,sep,dist,tr⟩
  have est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor := by
    intro S _ _ _ _
    obtain ⟨e,he,hfit⟩ := outer S
    exact ⟨e,he,fun U => height.le_iff.mp (hfit U)⟩
  have paid (i : I) : Paid (j+1) (p i) := by
    obtain ⟨D,hD,hd,hc'⟩ := hp i
    exact ⟨hprice,D,hD,height.le_iff.mp hd,fun g hg => ⟨(hc' g hg).1,(hc' g hg).2⟩⟩
  refine ⟨?_,r.first_of_estimates models est h ha hnt hc hfirst
    (height.le_iff.mp hu) paid hj hsection⟩
  rw [mul_assoc,← r.mass_power]
  exact r.classified_size models hc

open GI.Tasks

theorem charges (g : Generation) (m : ℝ) (hm : 0 ≤ m)
    (ho : ∀ i, 0 ≤ g.ordinary i) (hv : ∀ i, (g.equations i).Valid)
    (caseBound :
      ((∑ i, g.ordinary i) ≤ (9+4*3*20480) * m ∧ (∑ i, (g.equations i).charge) ≤ 4 * m)
      ∨ ((∑ i, g.ordinary i) ≤ 1024 * m ∧ (∑ i, (g.equations i).charge) ≤ 512 * m))
    {n : ℕ} (x : Fin n → ℝ)
    (hl : ∃ z : ℕ, (List.ofFn x ++ List.replicate z 0).Perm g.outputs) :
    m^4 + g.vectorCost + ∑ i, x i ^ 4 ≤ 2 ^ 75 * m ^ 4 := by
  refine Generation.charge_bound (g := g) ⟨ho,hv,?_⟩ hl
  rcases caseBound with ⟨ho',he'⟩|⟨ho',he'⟩
  · exact Generation.ordinary_bounds hm (by norm_num at ho' ⊢; exact ho') (by norm_num; exact he')
  exact Generation.preliminary_bounds hm ho' he'

theorem global (t : TaskTree) (N W : ℕ) (x y : GI.Tasks.Record)
    (h : t.Valid) (hN : 16 ≤ N) (hm : t.mass ≤ (N : ℝ)^2)
    (hp : t.label.potential ≤ 2^46 * ((Nat.log 2 N : ℝ) + 1))
    (hr : GI.Tasks.Record.Reaches t W x y) :
    t.nodes ≤ N^(2^70) ∧ t.charge ≤ (N : ℝ)^(2^70) ∧
      (∀ a, t.HasMass a → a ≤ (N : ℝ)^(2^70)) ∧
      y.parts.sum ≤ W * N^(18 * 2^63 + 2^70) := by
  obtain ⟨hn,hc,ha⟩ := TaskTree.count h hN hm hp
  exact ⟨hn,hc,ha,Initial.local_degree ⟨h,hN,hm,hp⟩ hr⟩

#print axioms Generation.charge_bound_small
#print axioms Generation.charge_bound
#print axioms TaskTree.count
#print axioms GI.Tasks.Record.principal_bound
#print axioms GI.Tasks.Record.quotient_bound
#print axioms GI.Tasks.Record.polynomial
#print axioms charges
#print axioms global
#print axioms growth
#print axioms Seed.relative
#print axioms Seed.detect
#print axioms Geck.SimplyLaced.generators
#print axioms DiagramExceptional.generators
#print axioms ClassicalFamily.aut_power
#print axioms ExplicitClassification.aut_power_of_order
#print axioms ExplicitClassification.aut_power
#print axioms Row.minimal
#print axioms Row.unique
#print axioms Row.full
#print axioms Row.repeat_kernel
#print axioms Row.dichotomy
#print axioms Row.proper
#print axioms Row.proper_scaled
#print axioms Row.classified_size
#print axioms Row.first_of_estimates
#print axioms Row.first
#print axioms step

end GI.Verification.ProperProjectionAudit
