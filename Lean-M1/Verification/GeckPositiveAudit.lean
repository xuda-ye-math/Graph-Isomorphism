import GITheory.Group.Height.Outer.Geck.Positive.Direction

/-!
# Independent sign, orbit and chamber checks

The cone is expanded as the additive closure of the simple roots.
The formulas below quantify over the Weyl group of the root pairing.
-/

namespace GI.Verify.GeckPositive

open RootPairing GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base) {μ ν : M}

theorem lattice (hμ : μ ∈ P.rootSpan ℤ) (hν : ν ∈ P.rootSpan ℤ) (i : ι) :
    height b (μ + ν) = height b μ + height b ν ∧ height b (P.root i) = b.height i :=
  ⟨height_add b hμ hν, height_root b i⟩

theorem signs (i : ι) :
    (P.root i ∈ AddSubmonoid.closure (P.root '' b.support) ↔ 0 < b.height i) ∧
    (-P.root i ∈ AddSubmonoid.closure (P.root '' b.support) ↔ ¬0 < b.height i) :=
  ⟨root_mem_iff b i, neg_root_mem_iff b i⟩

variable [Finite ι]

theorem coroot (h : μ ≠ 0) (hμ : μ ∈ AddSubmonoid.closure (P.root '' b.support)) :
    ∃ i : b.support, 0 < P.coroot' i μ :=
  weight_nonzero h hμ

theorem reduction (h : μ ≠ 0) (hμ : μ ∈ AddSubmonoid.closure (P.root '' b.support))
    (hs : ∀ w : P.weylGroup, w • μ ∈ AddSubmonoid.closure (P.root '' b.support) ∨
      -(w • μ) ∈ AddSubmonoid.closure (P.root '' b.support)) :
    ∃ w : P.weylGroup, ∃ i : b.support, ∃ n : ℕ, 0 < n ∧ w • μ = n • P.root i :=
  to_simple h hμ hs

theorem directions (h : μ ≠ 0) (hμ : μ ∈ AddSubmonoid.closure (P.root '' b.support)) :
    (∀ w : P.weylGroup, w • μ ∈ AddSubmonoid.closure (P.root '' b.support) ∨
      -(w • μ) ∈ AddSubmonoid.closure (P.root '' b.support)) ↔
      ∃ i, 0 < b.height i ∧ ∃ n : ℕ, 0 < n ∧ μ = n • P.root i :=
  sign_iff_direction h hμ

variable [P.IsReduced]

theorem reflection (i : b.support) :
    ∃ σ : Equiv.Perm {j // 0 < b.height j ∧ j ≠ i.val},
      ∀ j, (σ j).val = P.reflectionPerm i j :=
  ⟨reflectPos i, fun _ => rfl⟩

theorem generation (p : P.weylGroup → Prop) (one : p 1)
    (step : ∀ (i : b.support) (w : P.weylGroup), p w → p (weylGroup.ofIdx P i * w)) :
    ∀ w, p w :=
  fun w => weyl_induction b w one step

theorem chamber (w : P.weylGroup)
    (h : ∀ i : b.support, 0 < b.height (P.weylGroupToPerm w i)) : w = 1 :=
  weyl_eq_one_of_simple_pos b h

theorem separation {i j : ι} (hne : i ≠ j) :
    ∃ w : P.weylGroup, 0 < b.height (P.weylGroupToPerm w i) ∧
      ¬0 < b.height (P.weylGroupToPerm w j) :=
  separate_roots b hne

theorem longest :
    ∃! w : P.weylGroup, ∀ i, 0 < b.height (P.weylGroupToPerm w i) ↔ ¬0 < b.height i := by
  obtain ⟨w, hw⟩ := exists_weyl_longest b
  exact ⟨w, weyl_sign_reversal_iff b hw, fun v hv =>
    weyl_longest_unique b (u := v) (fun i hi hp => (hv i).mp hp hi) hw⟩

#print axioms lattice
#print axioms signs
#print axioms coroot
#print axioms reduction
#print axioms directions
#print axioms reflection
#print axioms generation
#print axioms chamber
#print axioms separation
#print axioms longest
#print axioms weylGroupToPerm_injective
#print axioms simpleWord_exchange
#print axioms exists_simple_preimage
#print axioms isPos_span

end GI.Verify.GeckPositive
