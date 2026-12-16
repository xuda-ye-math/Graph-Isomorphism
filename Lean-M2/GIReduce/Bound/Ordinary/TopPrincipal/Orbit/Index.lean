import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Lines

/-!
# Consequences of a failed projective search

Every commutant scalar fixes all annihilator classes. Overflow
therefore certifies a large projective group, and a large range of
every permutation projection detecting the action modulo scalars.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

theorem scalar_fixes (g : N.G) (hg : g ∈ N.Scalars) (v : N.V) :
    (action N).act (point N v) g = point N v := by
  have he : N.action.adjoint.act g = LinearMap.id :=
    LinearMap.ext ((N.action.adjoint.left_eq_one g).mp hg)
  rw [moved,point_eq,← N.action.move_annihilator,N.action.adjoint.subspaces_act,
    he,Submodule.map_id]

theorem scalar_kernel (N : Frame.{0,0} p P d) : N.Scalars ≤ (action N).toPerm.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  ext x
  rw [RightAction.toPerm_apply]
  exact Quotient.inductionOn x (scalar_fixes g⁻¹ (N.Scalars.inv_mem hg))

theorem overflow {v : N.V} {cap : ℕ} (h : scan N v cap = none) :
    cap < N.Scalars.index := by
  have he := Orbit.overflow (action N) (point N v) N.gens h
  rw [← Subgroup.index_ker] at he
  exact he.trans_le (Subgroup.index_antitone (scalar_kernel N))

theorem detects {G : Type*} [Group G] (f : N.G →* G) (h : f.ker ≤ N.Scalars) :
    N.Scalars.index ≤ Nat.card f.range := by
  rw [← Subgroup.index_ker]
  exact Subgroup.index_antitone h

variable {a R : ℕ} [DecidableEq P] (C : N.Chain a R)

theorem packed_bound :
    C.last.child.Scalars.index ≤ Nat.card C.packed.map.range :=
  detects C.packed.map C.kernel

theorem size_bound : C.last.child.Scalars.index ≤ C.packed.size.factorial := by
  refine (packed_bound C).trans (C.packed.map.range.card_le_card_group.trans ?_)
  rw [Nat.card_perm,Nat.card_fin]

theorem empty_bound (h : C.packed.slots = 0) : C.last.child.Scalars.index ≤ 1 := by
  have he := C.packed.width
  rw [h,zero_mul] at he
  exact (size_bound C).trans (Nat.factorial_le he)

end GI.Vector.Affine.Frame.Projected
