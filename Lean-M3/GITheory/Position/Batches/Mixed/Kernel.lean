import GITheory.Position.Batches.Mixed.Projection

/-!
# Exact identification of the branch subgroup

For an independent product lying in the actual stabilizer, the batch
factor is the restriction to the batch. Its parity is even on each
letter type and both factors fix discarded letters. Hence it belongs
to the kernel of the cut map. Together with the computed splitting,
this identifies the kernel and its two projections exactly.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

universe v

variable {G X : Type v} {ι S : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group S] (A : Layout G X ι) (B : Finset X)

theorem small_fixed {i : ι} (hi : A.letter i) {x : X} (hx : x ∈ A.tiny B i) :
    x ∉ B ∧ x ∉ A.kept B := by
  rw [tiny] at hx
  split at hx
  next h =>
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    refine ⟨h₂,fun hk => ?_⟩
    have he := ((A.mem_kept B x).mp hk).2
    rw [(A.mem_fiber _ _).mp h₁] at he
    exact h.not_ge (he hi)
  · contradiction

theorem product_mask (v : A.complement B) (m : A.batch B)
    (hs : Stable (v.val*m.val).val.outer B) :
    mask (v.val*m.val).val.outer B hs = m.val.val.outer := by
  have hv := (WreathAction.lock_iff _).mp (A.complement_le B v.property)
  ext x
  by_cases hx : x ∈ B
  · rw [mask_in _ hx,Subgroup.coe_mul,Wreath.mul_outer,Perm.mul_apply]
    exact (hv _ ((moved_mem A.action B m x).mpr hx)).1
  · rw [mask_out _ hx]
    exact ((within_iff A.action B _).mp m.property x hx).1.symm

variable (p : S →* A.ambient) (hp : ∀ g, Stable (p g).val.outer B)

theorem in_kernel {g : S} (v : A.complement B) (m : A.batch B) (he : v.val*m.val = p g) :
    g ∈ (A.observe B p hp).ker := by
  have ho : mask (p g).val.outer B (hp g) = m.val.val.outer := by
    have aux (a : A.ambient) (ha : Stable a.val.outer B) (e : v.val*m.val = a) :
        mask a.val.outer B ha = m.val.val.outer := by
      subst a
      exact A.product_mask B v m ha
    exact aux _ _ he
  apply MonoidHom.mem_ker.mpr
  funext i
  have hi : A.letter i.val := (Finset.mem_filter.mp i.property).2
  apply Prod.ext
  · change Perm.sign (mask (p g).val.outer (B ∩ A.fiber i.val)
      ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _))) = 1
    rw [← mask_inter (hp g) (A.stable_fiber (A.color_eq (p g)) i.val)]
    have eqmask (π σ : Perm X) (h : Stable π (A.fiber i.val)) (k : Stable σ (A.fiber i.val))
        (he : π = σ) : mask π (A.fiber i.val) h = mask σ (A.fiber i.val) k := by
      subst σ
      rfl
    exact (congrArg Perm.sign (eqmask _ _ _ (A.stable_fiber (A.color_eq m.val) i.val) ho)).trans
      (A.letter_sign m.val _ hi)
  · apply Perm.ext
    intro x
    apply Subtype.ext
    change (p g).val.outer x.val = x.val
    obtain ⟨h₁,h₂⟩ := A.small_fixed B hi x.property
    rw [← he, Subgroup.coe_mul,Wreath.mul_outer,Perm.mul_apply,
      show m.val.val.outer x.val = x.val from ((within_iff _ _ _).mp m.property _ h₁).1]
    exact ((within_iff _ _ _).mp v.property _ h₂).1

theorem kernel_iff (g : S) :
    g ∈ (A.observe B p hp).ker ↔
      ∃ v : A.complement B, ∃ m : A.batch B, v.val*m.val = p g :=
  ⟨A.split B p hp g,fun ⟨v,m,h⟩ => A.in_kernel B p hp v m h⟩

theorem actual_iff (v : A.complement B) :
    v ∈ A.actual B p hp ↔ ∃ g, ∃ m : A.batch B, v.val*m.val = p g := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,A.part B p hp g,A.factorization B p hp g⟩
  · rintro ⟨g,m,he⟩
    let k : (A.observe B p hp).ker := ⟨g,A.in_kernel B p hp v m he⟩
    exact ⟨k,(A.unique B ((A.factorization B p hp k).trans he.symm)).1⟩

end GI.Position.Batches.Mixed.Layout
