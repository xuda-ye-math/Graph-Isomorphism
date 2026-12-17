import GITheory.Abelian.Types.RowsDirect
import GITheory.Abelian.Types.Denominator

/-!
# The linear specialization of the general row quotient

For principal rows the abstract quotient by the invisible kernels
and the concrete enlargement by linear maps have the same denominator.
The factor maps are the original kernel actions on the components.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

theorem via_labels : (p.labels ρ).comap p.π = action ρ H :=
  RightAction.ext (funext fun a => funext (p.labels_apply ρ a))

variable (x y : V)

def principalRows : p.Rows (Index ρ H) where
  action := p.labels ρ
  table := table ρ H x y
  compatible := by rw [p.via_labels]; exact compatible ρ H x y

theorem principal_matches [Finite V] :
    Matches ((p.principalRows ρ x y).action.comap p.π) (p.principalRows ρ x y).table =
      {g | ρ.act g x = y} := by
  change Matches ((p.labels ρ).comap p.π) (table ρ H x y) = _
  rw [p.via_labels,table_matches]

def principalFactors : (p.principalRows ρ x y).Factors (fun a => ↥(Factor a)) where
  project a := (component a).left.rangeRestrict
  onto a := (component a).left.rangeRestrict_surjective
  silent := by
    intro a k g hk
    rw [MonoidHom.ker_rangeRestrict] at hk
    have he := (restrict_kernel (part_stable a) k).mp hk _ (column a x).property
    change _ ∈ table ρ H x y a _ ↔ _ ∈ table ρ H x y a _
    simp only [table,Set.mem_ofPred_eq,RightAction.act_mul,fixes a k.property,ρ.act_mul,he]
  move := by
    intro a g k
    change k ∈ (component a).left.rangeRestrict.ker ↔
      _ ∈ (component ((p.labels ρ).act a (p.π g))).left.rangeRestrict.ker
    rw [MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict,p.labels_apply]
    exact image_conjugate a g k

variable [Finite V] [Fintype (Index ρ H)]

theorem principal_denominator :
    (p.principalFactors ρ x y).denominator = (p.denote ρ).ker := by
  let S := p.principalRows ρ x y
  let B := p.principalFactors ρ x y
  have he (f : Index ρ H → H) :
      S.separately f ∈ B.denominator ↔ p.separately ρ f ∈ (p.denote ρ).ker := by
    rw [B.invisible,p.kernel_family]
    exact forall_congr' fun a => by
      change f a ∈ (component a).left.rangeRestrict.ker ↔ _
      rw [MonoidHom.ker_rangeRestrict]
  apply le_antisymm
  · intro z hz
    obtain ⟨f,rfl⟩ := S.separately_range.ge (B.inside hz)
    exact (he f).mp hz
  · intro z hz
    have ht : z ∈ (p.outer ρ).ker := ((p.denote_kernel ρ z).mp hz).1
    obtain ⟨f,rfl⟩ := (p.separately_range ρ).ge ht
    exact (he f).mpr hz

theorem principal_solution :
    (p.principalRows ρ x y).solutions = {z | (p.vectors ρ).act x z = y} := by
  ext z
  exact (p.denote_mem ρ x y z).symm

end GI.Abelian.Types.Projection
