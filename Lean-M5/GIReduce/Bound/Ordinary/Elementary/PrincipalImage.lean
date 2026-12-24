import GIReduce.Bound.Ordinary.Elementary.Cases
import GIReduce.Bound.Ordinary.Product

/-!
# The denoted first projection and its local kernel

On the actual denoted group, not on a possibly larger permutation
cover, the first-coordinate subgroup D has kernel D intersected with
the specified product of local groups. Its image on the module is
exactly the tested local image. This makes the section and order
bounds independent of hidden parts of the permutation cover.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)

def denote : q.leaf.frame.G →* j.cover.denote := j.cover.project.comp q.first

theorem denote_kernel : q.denote.ker ≤ q.upper.ker := by
  intro g hg
  have hk : q.first g ∈ j.cover.project.ker := hg
  rw [j.cover.ker_project] at hk
  have hu := v.strict.le (q.entry.above hk)
  exact (show q.first g ∈ U.cover.project.ker from U.cover.ker_project.ge hu)

theorem denote_class : GammaHat d q.denote.range := j.classBound.subgroup _

theorem local_membership (he : F.Exact) (g : q.leaf.frame.G) :
    q.denote g ∈ F.project.range ↔ g ∈ (q.top F).ker := by
  constructor
  · rintro ⟨x,hx⟩
    have hm : q.first g * x.val⁻¹ ∈ j.cover.project.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv]
      exact mul_inv_eq_one.mpr hx.symm
    rw [j.cover.ker_project] at hm
    have hh : q.first g ∈ F.top.ker := by
      rw [show F.top.ker = F.kernel from he]
      simpa only [inv_mul_cancel_right] using F.kernel.mul_mem (F.full hm) x.property
    exact hh
  · exact fun hg => ⟨⟨q.first g,F.via hg⟩,rfl⟩

theorem intersection (he : F.Exact) :
    (q.top F).ker.map q.denote = q.denote.range ⊓ F.project.range := by
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,rfl⟩,(q.local_membership F he g).mpr hg⟩
  · rintro ⟨⟨g,rfl⟩,hg⟩
    exact ⟨g,(q.local_membership F he g).mp hg,rfl⟩

abbrev localPart := F.project.range.subgroupOf q.denote.range

theorem localPart_eq (he : F.Exact) :
    q.localPart F = (q.top F).ker.map q.denote.rangeRestrict := by
  ext a
  constructor
  · intro ha
    obtain ⟨g,rfl⟩ := q.denote.rangeRestrict_surjective a
    exact ⟨g,(q.local_membership F he g).mp ha,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact (q.local_membership F he g).mpr hg

theorem localPart_card : Nat.card (q.localPart F) ≤ ∏ a, Nat.card (F.Part a) := by
  rw [← F.product_card,← Subgroup.card_map_of_injective (K := q.localPart F)
    q.denote.range.subtype_injective,localPart,Subgroup.subgroupOf_map_subtype]
  exact Subgroup.card_le_of_le inf_le_left

theorem lives_on_first : ∃ π : q.denote.range →* q.leaf.frame.action.left.range,
    Function.Surjective π ∧
      (∀ g, π (q.denote.rangeRestrict g) = q.leaf.frame.action.left.rangeRestrict g) ∧
      ∀ F : Ordinary.Frame j, F.Exact → (q.localPart F).map π = q.localImage F := by
  let φ := q.denote.rangeRestrict
  let ψ := q.leaf.frame.action.left.rangeRestrict
  have hk : φ.ker ≤ ψ.ker := by
    rw [show φ.ker = q.denote.ker from q.denote.ker_rangeRestrict,
      show ψ.ker = q.leaf.frame.action.left.ker from q.leaf.frame.action.left.ker_rangeRestrict]
    exact q.denote_kernel.trans q.linear_kernel
  let π := φ.liftOfSurjective q.denote.rangeRestrict_surjective ⟨ψ,hk⟩
  have hp (g) : π (φ g) = ψ g :=
    φ.liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv q.denote.rangeRestrict_surjective) ⟨ψ,hk⟩ g
  refine ⟨π,?_,hp,?_⟩
  · intro a
    obtain ⟨g,rfl⟩ := q.leaf.frame.action.left.rangeRestrict_surjective a
    exact ⟨φ g,hp g⟩
  · intro T ht
    rw [q.localPart_eq T ht,Subgroup.map_map,show π.comp q.denote.rangeRestrict = ψ
      from MonoidHom.ext hp]

theorem local_order (he : F.Exact) :
    Nat.card (q.localImage F) ≤ ∏ a, Nat.card (F.Part a) := by
  obtain ⟨π,_,_,hp⟩ := q.lives_on_first
  rw [← hp F he]
  exact (Nat.card_le_card_of_surjective _ (π.subgroupMap_surjective _)).trans
    (q.localPart_card F)

end GI.Faithful.Ordinary.Elementary.Task
