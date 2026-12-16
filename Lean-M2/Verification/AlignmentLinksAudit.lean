import GITheory.Group.Height.Alignment.Check

/-!
# Independent checks of the linked expansion

The first check expands selection into subgroup inclusions. The
second starts with actual row-null and residual lists and computes
the denominator without any supplied selection or class labels.
The third checks the quotient, restoration and local decrement on
the permutation cover.
-/

namespace GI.Verify.AlignmentLinks

open GI.Height GI.Height.Alignment GI.Faithful.Linked Subgroup

section Links

variable {K I : Type} [Group K] [Finite I] {A : I → Type} [∀ i, Group (A i)]
    [∀ i, Finite (A i)] (L : Links K A) (i : I)

omit [∀ i, Finite (A i)] in
theorem diagonal
    (hs : ∀ j, ¬ ((QuotientGroup.mk' (L.W j)).comp (L.row j)).ker ≤
      ((QuotientGroup.mk' (centralizer (L.W i : Set (A i)))).comp (L.row i)).ker)
    (w : L.W i) :
    ∃ x : K, L.row i x = w.val ∧ (∀ j, L.row j x ∈ L.W j) ∧
      ∀ j, ¬ (L.row j).ker ≤ (L.main i).ker → L.row j x = 1 := by
  have h := (L.selected_iff i).mpr hs
  obtain ⟨x,hx,hm,he⟩ := h.lift w
  exact ⟨x,hx,hm,fun j hj => he j (mt (h.linked_iff j).mp hj)⟩

omit [Finite I] in
theorem unselected {Φ : ℝ} (hc : ∀ j, (L.block j).Cost Φ)
    (hs : ∃ j, (L.remainder j).ker ≤ (L.main i).ker) (hn : Nontrivial (A i)) :
    potential (A i) + 1/64 ≤ Φ := by
  obtain ⟨j,hj⟩ := hs
  exact Links.unselected hc (fun h => h.1 j hj) hn

end Links

section Schedule

variable {G Q I X : Type} [Group G] [Group Q] [Finite G] [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)

theorem computed (p : ℕ) (hp : 0 < p) (hΦ : Real.logb 2 p = Φ)
    (h m : I → ℕ) (hh : ∀ i, h i = height (P.original.Factor i))
    (hm : ∀ i, m i = mass (P.original.Factor i))
    (l k : I → List P.top.ker) (hl : ∀ i, listGroup (l i) = residual (s.level i) P.top.ker)
    (hk : ∀ i, listGroup (k i) = P.original.null i)
    (order : List I) (ho : ∀ i, i ∈ order) :
    let b := fun i => mark p (h i) (m i)
    listGroup (Copies.generators P b l k order) = s.denominator ∧
      (Copies.generators P b l k order).length ≤ (order.map fun i => (l i).length).sum ∧
      ∀ g : P.hull, g ∈ s.expanded ↔ ∀ i, ∃ (a : G) (ha : P.top a = P.read g),
        Copies.check P b l k order g i a ha = true := by
  let b := fun i => mark p (h i) (m i)
  have hb (i) : b i = true ↔ Marked (P.original.Factor i) Φ := by
    unfold b
    rw [hh,hm]
    exact mark_iff hp hΦ
  exact ⟨s.generators_eq b hb l hl k hk order ho,
    Copies.residualLists_length P order _ l,s.checked_parameters b hb l hl k hk order ho⟩

omit [DecidableEq X] in
theorem restoration [Finite Q] :
    s.denominator.Normal ∧ s.denominator ≤ P.read.ker ∧ P.lift.range ≤ s.expanded ∧
    (∀ g ∈ s.expanded, (∃ a, s.quotient (P.lift a) = s.quotient g) ↔ ∃ a, P.lift a = g) ∧
    Function.Surjective s.top ∧
    Nonempty (s.top.ker ≃* ∀ i, P.original.Factor i ⧸ s.links.removed i) ∧
    (∀ i, Nontrivial (s.slot i).range → potential (s.slot i).range + 1/64 ≤ Φ) ∧
    (∑ i, mass (s.slot i).range) ≤ ∑ i, mass (P.original.Factor i) := by
  refine ⟨s.denominator_normal,s.denominator_le,s.lift_le,?_,s.top_onto,
    ⟨s.kernelEquiv⟩,s.slot_cost,s.sum_slot_mass⟩
  intro g hg
  constructor
  · rintro ⟨a,ha⟩
    exact (s.restore hg).mp ⟨_,⟨a,rfl⟩,ha⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,rfl⟩

end Schedule

#print axioms diagonal
#print axioms unselected
#print axioms computed
#print axioms restoration
#print axioms GI.Height.Alignment.available
#print axioms GI.Height.Alignment.supported_cut
#print axioms GI.Height.Alignment.Links.unselected
#print axioms GI.Height.Alignment.Links.Selected.lift
#print axioms GI.Height.Alignment.Links.Selected.link
#print axioms GI.Height.Alignment.Links.Selected.linked_iff
#print axioms GI.Height.Alignment.Links.assemble
#print axioms GI.Height.Alignment.Links.restore_child
#print axioms GI.Height.Alignment.Links.chooseTransport
#print axioms GI.Height.Alignment.Schedule.selected
#print axioms GI.Height.Alignment.Schedule.denominator_normal
#print axioms GI.Height.Alignment.Schedule.restore
#print axioms GI.Height.Alignment.Schedule.kernelEquiv
#print axioms GI.Height.Alignment.Schedule.kernel_apply
#print axioms GI.Height.Alignment.Schedule.slotEquiv
#print axioms GI.Height.Alignment.Schedule.slot_cost
#print axioms GI.Height.Alignment.Schedule.slot_conjugate
#print axioms GI.Height.Alignment.Schedule.slot_separate
#print axioms GI.Height.Alignment.Schedule.parameters
#print axioms GI.Height.Alignment.Schedule.determines
#print axioms GI.Height.Alignment.Schedule.select_iff
#print axioms GI.Height.Alignment.Schedule.sameClass_iff
#print axioms GI.Height.Alignment.Schedule.generators_eq
#print axioms GI.Height.Alignment.Schedule.checked_parameters
#print axioms GI.Height.Alignment.log_maximumWeight
#print axioms GI.Height.Alignment.mark_iff
#print axioms GI.Height.Alignment.mark_bits

end GI.Verify.AlignmentLinks
