import GIReduce.Vector.Homogeneous.Quartic.Attachment.Lifts

/-!
# The simultaneous subgroup loses precisely the old denominator

The raw simultaneous map is an embedding. On the denoted group its
kernel is exactly the invisible subgroup of the original problem.
This distinguishes a full preimage in the cover from an arbitrary
choice of representatives of the denoted intersection.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

variable [DecidableEq I] (o : I) (y : N.VectorPair)

theorem diagonal_injective : Function.Injective (A.diagonal S o y) := by
  intro g k h
  have ht : A.visibleTop S g = A.visibleTop S k :=
    congrArg (A.baseRows S o y).outer h
  have he : (A.onBlocks S).act o g = (A.onBlocks S).act o k := by
    rw [← A.newBlocks_apply,← A.newBlocks_apply,ht]
  have hx : A.transport S o o g = A.transport S o o k :=
    congrArg (fun z => A.baseValue S o ((A.baseRows S o y).atRow z o)) h
  have hr := congrArg Subtype.val hx
  simp only [transport,he] at hr
  exact mul_left_cancel (mul_right_cancel hr)

theorem diagonal_kernel_test (g : N.G) :
    A.diagonal S o y g ∈ (A.baseFactors S o y).denote.ker ↔
      A.visibleTop S g = 1 ∧ ∀ i, A.jointCover S o (A.transport S o i g) = 1 := by
  let M := A.baseRows S o y
  let D := A.baseFactors S o y
  have test (ht : A.visibleTop S g = 1) :
      A.diagonal S o y g ∈ D.denote.ker ↔
        ∀ i, A.jointCover S o (A.transport S o i g) = 1 := by
    have hz : A.diagonal S o y g ∈ M.outer.ker := ht
    obtain ⟨f,hf⟩ := M.separately_range.ge hz
    change _ ↔ ∀ i, A.baseAction S o (M.atRow (A.diagonal S o y g) i) = 1
    rw [← hf,D.denote_kernel,D.invisible]
    exact forall_congr' fun i => A.baseProject_ker S o (f i)
  constructor
  · intro h
    have ht : A.visibleTop S g = 1 := D.inside (D.denote_kernel.le h)
    exact ⟨ht,(test ht).mp h⟩
  exact fun h => (test h.1).mpr h.2

theorem diagonal_kernel :
    ((A.baseFactors S o y).denote.comp (A.diagonal S o y)).ker = A.denote.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← MonoidHom.mem_ker,A.diagonal_kernel_test]
  constructor
  · rintro ⟨ht,hx⟩
    have hm : A.denote g ∈ A.top.ker :=
      (A.reads g).mp (by rw [← A.oldPart_apply S g,ht,map_one])
    have hb (i : I) : (A.onBlocks S).act i g = i := by
      rw [← A.newBlocks_apply S i g,ht,RightAction.act_one]
    have he : A.linear.left (A.denote g) = 1 := by
      rw [A.linear.left_eq_one]
      intro x
      apply S.separate
      intro i
      have hi : S.τ.act i (A.denote g) = i := hb i
      have hmove := S.move i (A.denote g) x
      rw [hi] at hmove
      refine hmove.trans ?_
      have hlin := A.transport_linear S o i g x
      change ((S.localLinear A.topProjection o).act
        (A.jointCover S o (A.transport S o i g)) _).val = _ at hlin
      rw [hx,LinearRight.act_one,A.baseColumn_val,hb] at hlin
      exact (A.linear.vectors.actEquiv _).injective hlin.symm
    have hh : (A.linear.left.comp A.top.ker.subtype) ⟨A.denote g,hm⟩ =
        (A.linear.left.comp A.top.ker.subtype) 1 := by rw [map_one]; exact he
    exact congrArg Subtype.val (A.faithful hh)
  · intro hg
    have h : A.denote g = 1 := hg
    have ht : A.visibleTop S g = 1 := by
      rw [← MonoidHom.mem_ker,visibleTop,MonoidHom.ker_rangeRestrict,A.visible_joint_kernel,
        MonoidHom.mem_ker,MonoidHom.comp_apply,h,map_one]
    refine ⟨ht,fun i => ?_⟩
    have hb : (A.onBlocks S).act i g = i := by
      rw [← A.newBlocks_apply S i g,ht,RightAction.act_one]
    have he : A.toStabilizer S o (A.transport S o i g) = 1 := by
      apply Subtype.ext
      change A.denote (A.align S o i * g * (A.align S o ((A.onBlocks S).act i g))⁻¹) = 1
      rw [hb,map_mul,map_mul,map_inv,h,mul_one,mul_inv_cancel]
    rw [jointCover,MonoidHom.comp_apply,he,map_one]


end GI.Vector.Homogeneous.Relative

