import GITheory.Group.Services.Search.Domain
import GITheory.Abelian.Types.RowsGenerators

/-!
# A permutation cover on one copy of the parent domain per block

The synchronized group acts on block and point pairs. Evaluation on each
copy recovers the row element by faithfulness of the parent domain. The
top is already read from a row, so a separate top domain is unnecessary.
-/

namespace GI.Vector.Homogeneous.Split.Synchronized

open GI.Service GI.Abelian GI.Abelian.Types

variable {G P I : Type} [Group G] [Group P] {N : Subgroup G}
  {q : Projection N P} (A : q.Rows I) {n m : ℕ} (D : Domain G (Fin n))
  (e : I × Fin n ≃ Fin m)

def action : RightAction A.group (I × Fin n) where
  act x g := (A.action.act x.1 (A.outer g),D.ρ.act x.2 (A.atRow g x.1))
  act_one x := by rw [map_one,RightAction.act_one,A.atRow_one,RightAction.act_one]
  act_mul x g h := by rw [map_mul,RightAction.act_mul,A.atRow_mul,RightAction.act_mul]

theorem action_faithful [Nonempty I] : Function.Injective (action A D).toPerm := by
  intro g h he
  have hr (i : I) : A.atRow g i = A.atRow h i := by
    apply D.faithful
    apply inv_injective
    apply Equiv.ext
    intro x
    have ht := congrArg (fun v : Equiv.Perm (I × Fin n) => v⁻¹ (i,x)) he
    simp only [RightAction.inv_toPerm_apply] at ht ⊢
    exact congrArg Prod.snd ht
  obtain ⟨i⟩ := ‹Nonempty I›
  exact A.group_ext ((A.atRow_top g i).symm.trans
    ((congrArg q.π (hr i)).trans (A.atRow_top h i))) hr

def numbered : A.group →* Equiv.Perm (Fin m) :=
  e.permCongrHom.toMonoidHom.comp (action A D).toPerm

theorem numbered_apply (g : A.group) (i : I) (x : Fin n) :
    numbered A D e g (e (i,x)) =
      e (A.action.act i (A.outer g⁻¹), D.ρ.act x (A.atRow g⁻¹ i)) :=
  congrArg (e ∘ (action A D).toPerm g) (e.symm_apply_apply (i,x))

variable [Nonempty I]

def view : Domain A.group (Fin m) where
  ρ := RightAction.ofPerm (numbered A D e)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact e.permCongrHom.injective.comp (action_faithful A D)
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

theorem view_apply (g : A.group) (i : I) (x : Fin n) :
    (view A D e).ρ.toPerm g (e (i,x)) =
      e (A.action.act i (A.outer g⁻¹), D.ρ.act x (A.atRow g⁻¹ i)) := by
  change (RightAction.ofPerm _).toPerm _ _ = _
  rw [RightAction.toPerm_ofPerm,numbered_apply]

end GI.Vector.Homogeneous.Split.Synchronized
