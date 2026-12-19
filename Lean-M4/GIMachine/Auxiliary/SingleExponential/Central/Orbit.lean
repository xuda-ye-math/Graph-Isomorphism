import GIMachine.Auxiliary.SingleExponential.Central.Seed
import GITheory.Table.Fixed.Coordinates.Bundle

/-!
# A layer with physically ordered simple factors

The orbit exploration runs for the square of the permutation degree.
Its test uses one conjugate of the original atom. The large order bound
used to prove completeness does not enter the computation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Service GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential
open GI.Tables.Fixed GI.MinimalNormal

open scoped Classical

namespace Seed

variable (u : Seed)

abbrev shift := factorAction u.N

abbrev moved (g : u.v.G) := u.shift.act u.T g

instance (g : u.v.G) : (u.moved g).Normal :=
  (inferInstance : u.T.Normal).map _ (MulAut.conjNormal g⁻¹).surjective

theorem shifted (g : u.v.G) : MinimalNormal (u.moved g) :=
  u.component.map_equiv (MulAut.conjNormal g⁻¹)

theorem fixes (g : u.v.G) :
    u.moved g = u.T ↔ MulAut.conjNormal g⁻¹ (Atoms.element u.atom.val) ∈ u.T := by
  constructor
  · intro he
    rw [← he]
    exact Subgroup.mem_map_of_mem _ (Atoms.inside _)
  intro hv
  have hle : u.moved g ≤ u.T := Subgroup.map_le_iff_le_comap.mpr
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hv))
  exact (u.component.minimal _ inferInstance hle).resolve_left (u.shifted g).nontrivial

theorem same (g h : u.v.G) : u.moved g = u.moved h ↔
    MulAut.conjNormal (g*h⁻¹)⁻¹ (Atoms.element u.atom.val) ∈ u.T := by
  rw [← u.fixes]
  unfold moved
  rw [u.shift.act_mul]
  exact (u.shift.act_eq_iff (u.moved g) u.T h⁻¹ |>.trans
    (by rw [inv_inv]; exact eq_comm)).symm

def reps := Sift.stages u.shift u.T u.s (u.v.n ^ 2)

theorem distinct : (u.reps.map u.moved).Nodup := Sift.stages_nodup _ _ _ _

theorem covers : u.reps.length ≤ u.v.n ^ 2 ∧
    ∀ g, ∃ r ∈ u.reps, u.moved r = u.moved g := by
  have hn := Group.IsPerfect.not_isMulCommutative u.N
  obtain ⟨S,_,_,_,_,ι,_,_,⟨e⟩⟩ := u.minimal.power hn
  have hb := card_le_degree_pow u.v.D.ρ u.v.D.faithful
  rw [show Nat.card u.v.X = _ from Nat.card_eq_fintype_card,u.v.size,← Nat.pow_two] at hb
  have h := u.minimal.listFactors_spec hn u.component u.s u.top _
    (u.N.card_le_card_group.trans hb) e
  rw [listFactors,Nat.log_pow (by decide : 1 < 2)] at h
  refine ⟨(List.length_map _).symm.le.trans h.2.2.1,fun g => ?_⟩
  exact List.mem_map.mp ((h.2.2.2 _).mpr
    ((factorAt_iff e _).mpr ⟨inferInstance,u.shifted g⟩))

abbrev Index := Fin u.reps.length

abbrev pos (i : u.Index) := u.reps.get i

theorem unique : Function.Injective (fun i : u.Index => u.moved (u.pos i)) :=
  fun i j h => (u.distinct.of_map _).injective_get
    (List.inj_on_of_nodup_map u.distinct (u.reps.get_mem i) (u.reps.get_mem j) h)

def insert (i : u.Index) : u.T →* u.N :=
  (MulAut.conjNormal (u.pos i)⁻¹).toMonoidHom.comp u.T.subtype

theorem range (i : u.Index) : (u.insert i).range = u.moved (u.pos i) := by
  rw [insert,MonoidHom.range_comp,Subgroup.subtype_range]
  rfl

def bundle : Bundle u.N u.T u.reps.length where
  inc := u.insert
  mono i := (MulAut.conjNormal (u.pos i)⁻¹).injective.comp u.T.subtype_injective
  commute := by
    intro i j hij y z
    have hne : u.moved (u.pos i) ≠ u.moved (u.pos j) := fun he => hij (u.unique he)
    have hc := (u.shifted _).distinct_centralize (u.shifted _) hne
    rw [← u.range,← u.range] at hc
    exact (Subgroup.mem_centralizer_iff.mp (hc ⟨y,rfl⟩) _ ⟨z,rfl⟩).symm
  span := by
    intro D h
    apply Component.spans_conjugates _ (Atoms.spans u.atom.val)
    intro g
    obtain ⟨r,hr,he⟩ := u.covers.2 g⁻¹
    obtain ⟨i,rfl⟩ := List.get_of_mem hr
    have hi := h i
    rw [u.range,show u.moved (u.pos i) = u.moved g⁻¹ from he] at hi
    apply hi
    change _ ∈ u.T.map (MulAut.conjNormal (g⁻¹)⁻¹).toMonoidHom
    rw [inv_inv]
    exact Subgroup.mem_map_of_mem _ (Atoms.inside _)

abbrev layer : Central.Layer u.v.G where
  N := u.N
  nontrivial := u.minimal.nontrivial
  I := u.Index
  inhabited := ⟨⟨0,List.length_pos_of_mem (Sift.stages_one u.shift u.T u.s _)⟩⟩
  n := u.n
  large := u.large
  e := u.bundle.read.trans (MulEquiv.arrowCongr (Equiv.refl _) u.model)

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
