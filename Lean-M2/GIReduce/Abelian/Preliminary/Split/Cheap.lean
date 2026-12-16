import GIReduce.Abelian.Preliminary.Cover.Pairs
import GIReduce.Abelian.Preliminary.Controller.Spec

/-!
# Converting an arbitrary split input to one ordinary test

If the source lists do not contain the invisible subgroup, first
saturate both sides by that subgroup. This avoids a fullness hypothesis
on the input cosets.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} [Group H] (N : List H) (r : Request H)

def convert : Query (@Stage.Reply H H H) r.Reply :=
  .ask (.ordinary (Cover.question N (firstCopy r) r.second)) (fun a => .done a)

theorem convert_schedule (service : ∀ x : Stage H H H, x.Reply) :
    Stage.Schedule ((convert N r).requests service) ∧ (convert N r).localCost service = 0 :=
  ⟨.single _,rfl⟩

theorem convert_spec {G : Type*} [Group G] (q : H →* G) (hN : listGroup N = q.ker) :
    Spec r q ⊥ (convert N r) := by
  refine ⟨fun s => (convert_schedule N r s).1,fun _ => rfl,?_⟩
  intro s hs
  have he : answers ((convert N r).run s) =
      (Cover.saturate N (firstCopy r)).solutions ∩ (Cover.saturate N r.second).solutions :=
    hs _ List.mem_cons_self
  rw [Request.Good,he,Cover.saturate_exact q N _ hN,Cover.saturate_exact q N _ hN,
    firstCopy_image]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  rintro ⟨hx,y,hy,rfl⟩
  exact ⟨y,⟨hx,y,hy,rfl⟩,rfl⟩

end GI.Abelian.Preliminary.Split
