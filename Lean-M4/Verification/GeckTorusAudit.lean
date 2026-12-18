import GITheory.Group.Height.Outer.Geck.Torus.Height

/-!
# Independent audit of the torus and root permutations

These checks formulate the one-root action and fixed-point criterion
directly on elements. The final test gives a numerical height bound
for every subgroup of the outer group from the two coordinate charts.
-/

namespace GI.Verification.GeckTorusAudit

open GI.Geck.Bruhat GI.Simple GI.Height GI.Height.OuterBudget GI.Height.OuterBudget.Opposite

variable {G : Type} {I : Type*} [Group G] {U V H : Subgroup G}
    {X : I → Subgroup G} {F : I → Type*} [∀ i, Field (F i)] (w : RootWeights H X F)

theorem fixed_test (c : w.Coordinates U)
    (hs : ∀ i j, i ≠ j → ∃ h, w.χ i h = 1 ∧ w.χ j h ≠ 1)
    (i : I) (x : G) (hx : x ∈ U) :
    (∃ a, w.x i a = x) ↔ ∀ h : H, w.χ i h = 1 → h.val * x = x * h.val := by
  rw [← w.mem,c.fixed_iff hs i hx]
  simp only [mul_inv_eq_iff_eq_mul]

variable [∀ i, Finite (F i)]

theorem action_test (i : I) (a : MulAut G)
    (hx : (X i).map a.toMonoidHom = X i) (ht : H.map a.toMonoidHom = H)
    (hs : ∀ j (u : (F j)ˣ), ∃ h, w.χ j h = u^2) :
    ∃ (σ : F i ≃+* F i) (c : F i), c ≠ 0 ∧ ∀ z, a (w.x i z) = w.x i (σ z * c) := by
  let r := w.action i a hx ht hs
  exact ⟨r.field,r.coeff,r.ne,r.apply⟩

theorem kernel_test (A : Subgroup (MulAut G))
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (hp : ∀ (a : A) i, ∃ j, (X i).map a.val.toMonoidHom = X j)
    (hs : w.Squares) (gen : (⨆ i, X i) = ⊤) :
    ∃ π : A →* Equiv.Perm (Set.range X), Subgroup.derivedSeries π.ker 2 = ⊥ ∧
      ∀ a Y, (π a Y).val = Y.val.map a.val.toMonoidHom := by
  let p : PermutesRoots A X := hp
  exact ⟨p.permutation,w.kernel_metabelian p ht hs gen,p.permutation_apply⟩

theorem height_test [Finite G] [Finite I] (P : I → Prop)
    (hs : w.Squares)
    (hp : (w.reindex (fun i : {i // P i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ P i} => i.val)).Separated)
    (cu : (w.reindex (fun i : {i // P i} => i.val)).Coordinates U)
    (cv : (w.reindex (fun i : {i // ¬ P i} => i.val)).Coordinates V)
    (gen : (⨆ i, X i) = ⊤)
    (norm : ∀ a : MulAut G, ∃ g, MulAut.conj g * a ∈ pair U H)
    (hv : ∀ a : pair U H, V.map a.val.toMonoidHom = V)
    (L : Subgroup (Outer G)) :
    height L ≤ 2 + 256 * multiplier * Nat.card I := by
  have hu (a : pair U H) := ((mem_pair U H _).mp a.property).1
  have ht (a : pair U H) := ((mem_pair U H _).mp a.property).2
  let p := w.permutes_of_sides P hp hn cu cv hu hv ht
  have hk := w.kernel_metabelian p ht hs gen
  have he := fits_of_permutation_surjective (pair U H) (project U H)
    (project_onto norm) p.permutation hk L
  have hi := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := X))
  exact (height.le_iff.mpr he).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)

#print axioms RootWeights.Separated.injective
#print axioms RootWeights.Coordinates.fixed_iff
#print axioms RootWeights.Coordinates.centralizer_of_squares
#print axioms RootWeights.Coordinates.kernel_iff
#print axioms RootWeights.Coordinates.permutes
#print axioms RootWeights.action
#print axioms RootWeights.fieldMap
#print axioms RootWeights.derived_scalar
#print axioms RootWeights.metabelian
#print axioms PermutesRoots.permutation
#print axioms PermutesRoots.mem_kernel
#print axioms RootWeights.kernel_metabelian
#print axioms RootWeights.permutes_of_sides
#print axioms RootWeights.low_of_permutation
#print axioms RootWeights.low_of_sides
#print axioms RootWeights.low_pair
#print axioms RootWeights.low_opposites
#print axioms fixed_test
#print axioms action_test
#print axioms kernel_test
#print axioms height_test

end GI.Verification.GeckTorusAudit
