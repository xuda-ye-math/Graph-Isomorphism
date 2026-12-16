import GITheory.Group.Classification.Primitive

/-!
# The subset-action alternative

The interface follows the mathematical statement in
[Maróti's almost simple case](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/blob/024b9e6b063e6f74f60025cf52f70a0578f1eca0/Maroti/Interface.lean).
A perfect group contained in the image of a symmetric group and containing
the image of its alternating group is that alternating image. For degree at
least five and a nontrivial target this gives an isomorphism even without
knowing the subset size.
-/

namespace GI.Simple.Maroti

open Equiv
open scoped commutatorElement

variable {X : Type*} {m k : ℕ}

theorem alternating_of_between {A : Type*} [Group A] (f : Perm (Fin m) →* A)
    (hm : 5 ≤ m) (G : Subgroup A) [Group.IsPerfect G] [Nontrivial G]
    (hg : G ≤ f.range) (ha : ∀ a : alternatingGroup (Fin m), f a ∈ G) :
    Nonempty (G ≃* alternatingGroup (Fin m)) := by
  let p := (f.comp (alternatingGroup (Fin m)).subtype).codRestrict G ha
  have hs : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← Group.IsPerfect.commutator_eq_top,commutator_def]
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    obtain ⟨x,hx⟩ := hg g.property
    obtain ⟨y,hy⟩ := hg h.property
    have he : ⁅x,y⁆ ∈ alternatingGroup (Fin m) := by
      rw [Perm.mem_alternatingGroup,map_commutatorElement,commutatorElement_eq_one_iff_commute]
      exact mul_comm _ _
    refine ⟨⟨⁅x,y⁆,he⟩,Subtype.ext ?_⟩
    change f ⁅x,y⁆ = _
    rw [map_commutatorElement,hx,hy]
    rfl
  have : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by simpa using hm)
  have hi : Function.Injective p := by
    apply p.ker_eq_bot_iff.mp
    apply p.normal_ker.eq_bot_or_eq_top.resolve_right
    intro hp
    exact top_ne_bot ((MonoidHom.range_eq_top.mpr hs).symm.trans
      (MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ker_eq_top_iff.mp hp)))
  exact ⟨(MulEquiv.ofBijective p ⟨hi,hs⟩).symm⟩

abbrev Subsets (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

private def onSets (g : Perm (Fin m)) (s : Subsets m k) : Subsets m k :=
  ⟨s.val.map g.toEmbedding,by rw [Finset.card_map,s.property]⟩

def subsetAction : Perm (Fin m) →* Perm (Subsets m k) where
  toFun g := {
    toFun := onSets g
    invFun := onSets g.symm
    left_inv := fun _ => Subtype.ext (by simp [onSets,Finset.map_map])
    right_inv := fun _ => Subtype.ext (by simp [onSets,Finset.map_map]) }
  map_one' := Perm.ext fun _ => Subtype.ext Finset.map_refl
  map_mul' _ _ := Perm.ext fun _ => Subtype.ext (by
    simp [onSets,Finset.map_map]
    rfl)

def SubsetCase (G : Subgroup (Perm X)) : Prop :=
  ∃ (m k : ℕ) (e : X ≃ Subsets m k), 5 ≤ m ∧
    (∀ g ∈ G, ∃ h : Perm (Fin m), e.permCongr g = subsetAction h) ∧
    ∀ a : alternatingGroup (Fin m), e.symm.permCongr (subsetAction a) ∈ G

theorem SubsetCase.alternating {G : Subgroup (Perm X)} [Group.IsPerfect G] [Nontrivial G]
    (h : SubsetCase G) :
    ∃ m, 5 ≤ m ∧ Nonempty (G ≃* alternatingGroup (Fin m)) := by
  obtain ⟨m,k,e,hm,hg,ha⟩ := h
  let f := e.symm.permCongrHom.toMonoidHom.comp subsetAction
  refine ⟨m,hm,alternating_of_between f hm G ?_ ha⟩
  intro g h
  obtain ⟨x,hx⟩ := hg g h
  exact ⟨x,e.permCongr.symm_apply_eq.mpr hx.symm⟩

end GI.Simple.Maroti



