import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LetterSearch
import GITheory.Group.Maps.Compute

/-!
# Reading letter transitions from paired generators

Once the paired letter images are supplied, both searches need only
the two natural permutation domains. Sifting their graph computes
the triple table. The abstract map is used only in the correctness
proof.
-/

namespace GI.Vector.Coordinates.LetterSearch

open GI.Tables.Label.Decode

variable {n m : ℕ} (hn : 7 ≤ n) (hm : 7 ≤ m) (l : List (Alt m × Alt n))
    {e : Alt n ≃* Alt m} (hl : listGroup l = equalPairs (MonoidHom.id _) e.toMonoidHom)

def graphImage (x : Alt n) : Alt m :=
  Paired.lift (RightAction.ofPerm (Alt m).subtype) (RightAction.ofPerm (Alt n).subtype)
    (List.finRange m) (List.finRange n) l x

include hl in
theorem graphImage_eq (x : Alt n) : graphImage l x = e x :=
  Paired.lift_correct _ _ _ _ List.mem_finRange List.mem_finRange
    (by rw [RightAction.toPerm_ofPerm]; exact (Alt m).subtype_injective)
    (by rw [RightAction.toPerm_ofPerm]; exact (Alt n).subtype_injective)
    l hl x ⟨e x,rfl⟩

def graphTable : List (Alt n × Alt m) :=
  (triples n).map fun t =>
    let g := cycle t.1 t.2.1 t.2.2
    (g,graphImage l g)

include hl in
theorem graphTable_eq : graphTable l = table e := by
  unfold graphTable table
  exact List.map_congr_left fun _ _ => Prod.ext rfl (graphImage_eq l hl _)

def fromGraph : Fin n ≃ Fin m :=
  let t := graphTable l
  { toFun := forward hm t
    invFun := backward hn t
    left_inv := fun x => by
      unfold t
      rw [graphTable_eq l hl]
      exact (compute hn hm e).symm_apply_apply x
    right_inv := fun y => by
      unfold t
      rw [graphTable_eq l hl]
      exact (compute hn hm e).apply_symm_apply y }

theorem fromGraph_eq (f : Fin n ≃ Fin m) (hf : f.altCongrHom = e) :
    fromGraph hn hm l hl = f := by
  apply Equiv.ext
  intro x
  change forward hm (graphTable l) x = f x
  rw [graphTable_eq l hl]
  exact forward_eq hn hm e f hf x

variable {U : Type} [Group U] (s : List U) (p : U →* Alt n) (q : U →* Alt m)

theorem graph_of_images (hs : listGroup s = ⊤) (hp : Function.Surjective p)
    (hq : ∀ u, q u = e (p u)) :
    listGroup (s.map (q.prod p)) = equalPairs (MonoidHom.id _) e.toMonoidHom := by
  rw [listGroup_map,hs,Subgroup.map_top]
  ext ⟨x,y⟩
  rw [mem_equalPairs]
  constructor
  · rintro ⟨u,he⟩
    change (q u,p u) = (x,y) at he
    rw [Prod.mk.injEq] at he
    exact he.1.symm.trans ((hq u).trans (congrArg e he.2))
  intro he
  obtain ⟨u,rfl⟩ := hp y
  exact ⟨u,Prod.ext ((hq u).trans he.symm) rfl⟩

end GI.Vector.Coordinates.LetterSearch
