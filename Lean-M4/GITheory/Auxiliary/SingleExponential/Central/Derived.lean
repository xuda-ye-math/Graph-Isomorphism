import GITheory.Auxiliary.SingleExponential.Central.Loop
import GITheory.Auxiliary.SingleExponential.Operators.Simple
import GITheory.Vector.Selection.Large
import Mathlib.FieldTheory.Finite.Basic

/-!
# Field-fixed returns from a derived subgroup

The field automorphisms on a point stabilizer commute. Taking its derived
subgroup therefore forces the field action to be trivial. The ordered
cosets of this subgroup can be formed without enumerating field maps.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable (P : Prescription F G I)

variable (i : I)

abbrev stab := P.ρ.stabilizer i
def derived := (commutator (P.stab i)).map (P.stab i).subtype

theorem fixes {g : G} (hg : g ∈ P.derived i) : P.ρ.act i g = i :=
  Subgroup.map_subtype_le _ hg

def pull : P.stab i →* (P.K i ≃ₐ[F] P.K i) where
  toFun g := (P.σ (show P.ρ.act i g.val = i from g.property)).symm
  map_one' := by
    apply inv_injective
    exact AlgEquiv.ext (P.σ_one i)
  map_mul' := by
    intro g h
    apply inv_injective
    apply AlgEquiv.ext
    exact fun x => (P.σ_mul (show P.ρ.act i g.val = i from g.property)
      (show P.ρ.act i h.val = i from h.property) x).symm

theorem unchanged {g : G} (hg : g ∈ P.derived i) (x : P.K i) :
    P.σ (P.fixes i hg) x = x := by
  obtain ⟨y,hy,rfl⟩ := hg
  have h := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (P.pull i) hy)
  exact congrArg (fun e : P.K i ≃ₐ[F] P.K i => e.symm x) h

variable {X : Type} [Fintype X] (π : G →* Equiv.Perm X)
    (hf : Function.Injective π)

include hf in
theorem derived_width [Finite I] :
    (P.derived i).index ≤ 2 ^ (2 * Fintype.card X) * Nat.card I := by
  let := Finite.of_injective π hf
  rw [derived,Subgroup.index_map_subtype]
  exact Nat.mul_le_mul (Operators.Escape.derived_index (π.comp (P.stab i).subtype)
    (hf.comp (P.stab i).subtype_injective)) (Selection.index_stabilizer P.ρ i)

abbrev labels := (P.derived i).map π

def numbered : P.derived i ≃* P.labels i π := MulEquiv.ofBijective (π.subgroupMap _)
  ⟨π.subgroupMap_injective _ hf,π.subgroupMap_surjective _⟩

def loop : P.Loop (P.labels i π) where
  i := i
  lift := (P.derived i).subtype.comp (P.numbered i π hf).symm.toMonoidHom
  fixed g := P.fixes i ((P.numbered i π hf).symm g).property
  trivial g := P.unchanged i ((P.numbered i π hf).symm g).property

end Prescription
end GI.Auxiliary.SingleExponential.Central
