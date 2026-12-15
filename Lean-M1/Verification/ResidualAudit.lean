import GITheory.Position.Bound
import GITheory.Group.Services.Index

/-!
# Independent audit of the short-support residual bound

Work with an actual subgroup of the permutational wreath product. Check
the support and normal subgroup against the elementwise description,
allow a separate ambient local subgroup at each slot, then recover both
the logarithmic estimate and the claimed subgroup above the kernel.

The final check uses the elementary permutation subgroup bound, with
an independent reduction to the image action. No external primitive
group estimate or large-degree restriction appears in the conclusion.
-/

noncomputable section

namespace GI.Position.ResidualAudit

universe u v

theorem primitive_image {A : Type u} [Group A] {Y : Type v} (ρ : RightAction A Y)
    (h : ρ.Primitive) : (RightAction.ofPerm ρ.toPerm.range.subtype).Primitive := by
  let σ := RightAction.ofPerm ρ.toPerm.range.subtype
  have he (g : A) (x : Y) : σ.act x (ρ.toPerm.rangeRestrict g) = ρ.act x g :=
    ρ.inv_toPerm_apply g x
  refine ⟨?_,h.nontrivial,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := h.transitive x y
    exact ⟨_,(he g x).trans hg⟩
  · intro r hr
    apply h.partitions
    intro x y hxy g
    rw [← he, ← he]
    exact hr hxy _

/-- A conventional primitive subgroup bound implies the exact premise for
arbitrary, potentially nonfaithful, actions. -/
theorem of_primitive_subgroup_bound {m : ℕ}
    (h : ∀ (Y : Type v) [Fintype Y] [DecidableEq Y] (P : Subgroup (Equiv.Perm Y)),
      (RightAction.ofPerm P.subtype).Primitive → 2^100 < Nat.card Y → Nat.card Y ≤ m →
      ¬ alternatingGroup Y ≤ P → Nat.card P ≤ 4 ^ Nat.card Y) :
    PrimitiveOrder.{u,v} m := by
  intro A _ _ Y _ _ ρ hρ hlarge hmax hnot
  apply (h Y _ (primitive_image ρ hρ) hlarge hmax hnot).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem solvable_over {A : Type u} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (c : CompositionChain (A ⧸ N)) :
    ∃ H : Subgroup A, N ≤ H ∧ Group.IsSolvable (H ⧸ N.subgroupOf H) ∧ H.index ≤ c.beta := by
  let π := QuotientGroup.mk' N
  have hπ := QuotientGroup.mk'_surjective N
  obtain ⟨D,hD,hi⟩ := c.exists_solvable
  let H := D.comap π
  have he : N.subgroupOf H = (π.subgroupComap D).ker := by
    ext g
    have hk : π.ker = N := QuotientGroup.ker_mk' N
    change g.val ∈ N ↔ g ∈ (π.subgroupComap D).ker
    have hg : g.val ∈ N ↔ g.val ∈ π.ker := by rw [hk]
    rw [hg, MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e := (QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (π.subgroupComap_surjective D hπ))
  exact ⟨H, (QuotientGroup.ker_mk' N).ge.trans (π.ker_le_comap D),
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
    (D.index_comap_of_surjective hπ).le.trans hi⟩

variable {G I : Type v} [Group G] [Fintype I] (S : Subgroup (Wreath G I))

abbrev slots := WreathAction.slots S.subtype

open scoped Classical in
def support (K : Subgroup S) :=
  Finset.univ.filter fun i => ∃ g ∈ K, g.val.outer i ≠ i ∨ g.val.base i ≠ 1

theorem support_eq (K : Subgroup S) : (slots S).support K = support S K := by
  classical
  ext i
  rw [WreathAction.support_iff, support, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Subgroup.coe_subtype]

theorem kernel_eq (t : ℕ) :
    (slots S).kernel t =
      Subgroup.closure {g | ∃ K : Subgroup S, Group.IsPerfect K ∧
        (support S K).card ≤ t ∧ g ∈ K} := by
  simp only [Slots.kernel, Slots.small, support_eq]

variable [Finite G] {t : ℕ} (A : I → Subgroup G)
    (hloc : ∀ i, ∀ g : S, g.val.outer i = i → g.val.base i ∈ A i)
    (hl : ∀ i, Nat.card (A i) ≤ 2^t)

omit [Fintype I] in
include hloc hl in
theorem local_bound (i : I) : Nat.card (WreathAction.localMap S.subtype i).range ≤ 2^t := by
  have h : (WreathAction.localMap S.subtype i).range ≤ A i := by
    rintro _ ⟨g,rfl⟩
    exact hloc i g.val g.property
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)).trans (hl i)

def Verified (t : ℕ) : Prop :=
  (∀ c : CompositionChain (S ⧸ (slots S).kernel t),
    c.beta ≤ 2^(245 * Fintype.card I) ∧ Real.logb 2 c.beta ≤ 245 * (Fintype.card I : ℝ)) ∧
  ∃ H : Subgroup S, (slots S).kernel t ≤ H ∧
    Group.IsSolvable (H ⧸ ((slots S).kernel t).subgroupOf H) ∧
    H.index ≤ 2^(245 * Fintype.card I)

include hloc hl in
theorem residual (hprim : PrimitiveOrder.{v,v} (Fintype.card I)) (ht : 0 < t)
    (hd : Fintype.card I ≤ 2^t) : Verified S t := by
  have h := local_bound S A hloc hl
  have hb := WreathAction.residual S.subtype hprim ht hd h
  constructor
  · intro c
    refine ⟨hb c, ?_⟩
    have hlog := (WreathAction.action S.subtype).residual_log hprim ht hd h c
    exact hlog
  · obtain ⟨c⟩ := CompositionChain.exists_for (S ⧸ (slots S).kernel t)
    obtain ⟨H,hH,hs,hi⟩ := solvable_over _ c
    exact ⟨H,hH,hs,hi.trans (hb c)⟩

theorem small (ht : 0 < t) (hd : Fintype.card I ≤ 2^t) (hg : Nat.card G ≤ 2^t)
    (hsmall : Fintype.card I ≤ 2^100) : Verified S t :=
  residual S (fun _ => ⊤) (fun _ _ _ => Subgroup.mem_top _)
    (fun _ => (Subgroup.card_le_card_group _).trans hg) (primitive_small hsmall) ht hd

theorem of_log {m t : ℕ} (hm : 0 < m) (h : Real.logb 2 m ≤ (t : ℝ)) : m ≤ 2^t := by
  have he := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h
  rw [Real.rpow_natCast] at he
  exact_mod_cast he

include hloc in
theorem of_pp (ht : 1 ≤ t)
    (hd : 1 ≤ Fintype.card I) (hd' : Real.logb 2 (Fintype.card I) ≤ (t : ℝ))
    (hl' : ∀ i, Real.logb 2 (Nat.card (A i)) ≤ (t : ℝ)) : Verified S t :=
  residual S A hloc (fun i => of_log Nat.card_pos (hl' i)) (by
    intro G _ _ Y _ _ ρ hp _ _ hn
    have h := Primitive.order (primitive_image ρ hp) hn
    rw [Nat.card_eq_fintype_card (α := Y)]
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))) ht (of_log hd hd')

#print axioms GI.Position.WreathAction.residual_bound
#print axioms GI.Position.WreathAction.solvable_bound

#print axioms of_primitive_subgroup_bound
#print axioms kernel_eq
#print axioms of_pp
#print axioms small

end GI.Position.ResidualAudit
