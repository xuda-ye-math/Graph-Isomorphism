import GITheory.Group.Height.Outer.Wilson.Kernel.Height

/-!
# Audit of the two-layer root permutation bound

Verify the height estimate for sixteen roots using the multiplication
law, the exact torus weights, the positive and negative commutator
bounds, generation, and normalization by inner automorphisms.
-/

namespace GI.Verification.WilsonKernelAudit

open GI.Simple GI.Height GI.Height.OuterBudget.Opposite GI.Wilson

variable {G F : Type} [Group G] [Finite G] [Field F] [CharP F 2] [Finite F]
    {H U V : Subgroup G} {X : Fin 16 → Subgroup G} {τ : F ≃+* F}

omit [Finite G] in
theorem three (w : RootData H X τ) {A : Subgroup (MulAut G)}
    (hx : ∀ a : A, ∀ i, (X i).map a.val.toMonoidHom = X i)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (gen : (⨆ i, X i) = ⊤) : Subgroup.derivedSeries A 3 = ⊥ :=
  w.derived_three A.subtype hx ht A.subtype_injective gen

theorem sixteen
    (twist : ∀ a, τ (τ a) = a^2)
    (x : Fin 16 → F → F → G)
    (mul : ∀ i a b c d, x i a b * x i c d = x i (a+c) (b+d+a*τ c))
    (first : ∀ i a b c d, x i a b = x i c d → a = c)
    (mem : ∀ i g, g ∈ X i ↔ ∃ a b, x i a b = g)
    (χ : Fin 16 → H →* Fˣ)
    (scale : ∀ i (h : H) a b, h.val * x i a b * h.val⁻¹ =
      x i ((χ i h).val * a) ((χ i h).val * τ (χ i h).val * b))
    (onto : ∀ i, Function.Surjective (χ i))
    (gu : (⨆ i, ⨆ _ : i.val < 8, X i) = U)
    (gv : (⨆ i, ⨆ _ : ¬ i.val < 8, X i) = V)
    (sep : ∀ i j, (i.val < 8 ↔ j.val < 8) → i ≠ j → ∃ h, χ i h = 1 ∧ χ j h ≠ 1)
    (comm : ∀ i j, (i.val < 8 ↔ j.val < 8) → i < j →
      ⁅X i,X j⁆ ≤ ⨆ k, ⨆ _ : i < k ∧ k < j, X k)
    (gen : (⨆ i, X i) = ⊤)
    (hv : ∀ a : pair U H, V.map a.val.toMonoidHom = V)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U H) :
    (∀ Y : Subgroup (Outer G), height Y ≤ 3 + 256 * 2^16 * 16) ∧
    ∃ e, e^2 ≤ 256 * max (2^64) (volume G) ∧ ∀ Y : Subgroup (Outer G), height Y ≤ e := by
  let w : RootData H X τ := ⟨twist,x,mul,first,mem,χ,scale,onto⟩
  let P (i : Fin 16) := i.val < 8
  have cu : w.Side P U := by
    refine ⟨gu,fun i j hi hj => sep i j (iff_of_true hi hj),?_⟩
    intro i j hi hj hij
    refine (comm i j (iff_of_true hi hj) hij).trans (iSup_le fun k => iSup_le fun hk => ?_)
    exact le_iSup_of_le k (le_iSup_of_le ⟨lt_trans hk.2 hj,hk⟩ le_rfl)
  have cv : w.Side (fun i => ¬ P i) V := by
    refine ⟨gv,fun i j hi hj => sep i j (iff_of_false hi hj),?_⟩
    intro i j hi hj hij
    refine (comm i j (iff_of_false hi hj) hij).trans (iSup_le fun k => iSup_le fun hk => ?_)
    exact le_iSup_of_le k (le_iSup_of_le ⟨fun h => hi (lt_trans hk.1 h),hk⟩ le_rfl)
  have hq := project_onto norm
  have hu := fun a : pair U H => ((mem_pair U H _).mp a.property).1
  have ht := fun a : pair U H => ((mem_pair U H _).mp a.property).2
  have h := w.fits_of_permutation (w.permutes_of_sides P cu cv hu hv ht) ht gen (project U H) hq
  have hc : Nat.card (Set.range X) ≤ 16 :=
    (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := X))).trans
      (by rw [Nat.card_fin])
  obtain ⟨e,he,hf⟩ := w.low_pair P cu cv gen hv hq (by rw [Nat.card_fin]; decide)
  exact ⟨fun Y => (height.le_iff.mpr (h Y)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _),
    e,he,fun Y => height.le_iff.mpr (hf Y)⟩

#print axioms RootData.fixes_iff
#print axioms RootData.coset_fixed
#print axioms RootData.Side.peel
#print axioms RootData.Side.fixed
#print axioms RootData.Side.centralizer
#print axioms RootData.Side.fixed_iff
#print axioms RootData.permutes_of_sides
#print axioms RootData.derived_character
#print axioms RootData.derived_scalar
#print axioms RootData.derived_param
#print axioms RootData.derived_translation
#print axioms RootData.derived_three
#print axioms RootData.kernel_three
#print axioms RootData.fits_of_permutation
#print axioms RootData.low_pair
#print axioms RootData.low_opposites
#print axioms three
#print axioms sixteen

end GI.Verification.WilsonKernelAudit
