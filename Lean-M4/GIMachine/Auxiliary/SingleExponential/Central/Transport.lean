import GIMachine.Auxiliary.SingleExponential.Central.Orbit
import GITheory.Auxiliary.SingleExponential.Central.Projection

/-!
# Reading the transition between two factors

A representative r names the factor r⁻¹ T r. For a transition from i
to j under g the element rⱼ g rᵢ⁻¹ acts on T. Its action on the ordered
alphabet is exactly the relabelling used by the complement projection.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Service GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential
open GI.Tables.Fixed GI.MinimalNormal

open GI.Auxiliary.SingleExponential.Central

namespace Seed

variable (u : Seed)

theorem slot (i : u.Index) (x : u.T) : u.layer.slot i (u.model x) = u.insert i x := by
  apply u.layer.e.injective
  funext j
  rw [u.layer.at_slot]
  change _ = u.model (u.bundle.read (u.bundle.inc i x) j)
  rw [Bundle.read_inc]
  split
  · next h => rw [h,Pi.mulSingle_eq_same]
  · next h => rw [Pi.mulSingle_eq_of_ne h,map_one]

theorem embedded (i : u.Index) (t : u.layer.T) :
    u.layer.embed i t =
      (u.pos i)⁻¹ * (u.model.symm t).val.val * u.pos i := by
  have h := u.slot i (u.model.symm t)
  rw [MulEquiv.apply_symm_apply] at h
  change (u.layer.slot i t).val = _
  rw [h]
  change (MulAut.conjNormal (u.pos i)⁻¹ (u.model.symm t).val).val = _
  rw [MulAut.conjNormal_apply,inv_inv]

abbrev route (g : u.v.G) : Equiv.Perm u.Index := u.layer.route g

def localMap (g : u.v.G) (i : u.Index) : MulAut u.T :=
  u.model.trans ((u.layer.change g i).trans u.model.symm)

def transport (g : u.v.G) (i : u.Index) : u.v.G :=
  u.pos (u.route g i) * g * (u.pos i)⁻¹

theorem transfer (g : u.v.G) (i : u.Index) (x : u.T) :
    MulAut.conjNormal (u.transport g i) x.val = (u.localMap g i x).val := by
  have h := u.layer.move_any g i (u.model x)
  have he : u.layer.change g i (u.model x) = u.model (u.localMap g i x) :=
    (u.model.apply_symm_apply _).symm
  rw [he,u.slot,u.slot] at h
  change MulAut.conjNormal g (MulAut.conjNormal (u.pos i)⁻¹ x.val) =
    MulAut.conjNormal (u.pos (u.route g i))⁻¹ (u.localMap g i x).val at h
  rw [transport,map_mul,map_mul]
  change MulAut.conjNormal (u.pos (u.route g i))
    (MulAut.conjNormal g (MulAut.conjNormal (u.pos i)⁻¹ x.val)) = _
  rw [h,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem destination (g : u.v.G) (i j : u.Index) :
    u.moved (u.pos i * g⁻¹) = u.moved (u.pos j) ↔ j = u.route g i := by
  have ht : u.moved (u.pos i * g⁻¹) = u.moved (u.pos (u.route g i)) := by
    rw [u.same,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc]
    exact (u.transfer g i (Atoms.original u.atom.val)).symm ▸
      (u.localMap g i (Atoms.original u.atom.val)).property
  rw [ht]
  exact ⟨fun he => (u.unique he).symm,fun he => he ▸ rfl⟩

abbrev permutation (g : u.v.G) (i : u.Index) : Equiv.Perm (Fin u.n) :=
  u.alpha.perm (u.localMap g i)

theorem change_eq (g : u.v.G) (i : u.Index) :
    u.layer.change g i = MulAut.conjNormal (u.permutation g i) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨x,rfl⟩ := u.model.surjective t
  exact (u.model.apply_symm_apply _).symm.trans (u.alpha.relabel u.nine (u.localMap g i) x)

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
