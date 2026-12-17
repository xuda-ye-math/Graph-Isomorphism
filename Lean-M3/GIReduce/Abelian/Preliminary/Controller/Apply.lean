import GIReduce.Abelian.Preliminary.Controller.Spec
import GIReduce.Abelian.Preliminary.Direct.Correct
import GIReduce.Abelian.Preliminary.Aggregate.Script

/-!
# Direct and split scripts in the common controller interface

All branches, including unsuccessful matching or quotient replies,
have the same schedule guarantee. The tests themselves supply the
local service charges through the controller.
-/

namespace GI.Abelian.Preliminary

variable {H P U W : Type} [Group H] [Group P] [Group U] [Group W]
    {G : Type*} [Group G] {q : H →* G} {Z : Subgroup G}
    {f : H →* P} {g : H →* U} {z : H →* W} {r : Request H}

omit [Group P] [Group U] in
theorem close_cost (p : Option (GeneratorCoset (H × H))) (s : ∀ x : Stage H P U, x.Reply) :
    (close p).localCost s = 0 := by
  cases p <;> rfl

theorem Direct.Script.spec (d : Direct.Script (firstCopy r) r.second f g z)
    (hz : Resolves q z Z) (h : d.Calibrated) : Spec r q Z d.dialogue := by
  refine ⟨d.schedule,?_,?_⟩
  · intro s
    let a : Option (GeneratorCoset P) := s (.matching (test f d.matched r.second))
    change (d.next (d.first.pullAnswer r.second.rep a)).localCost s = 0
    generalize d.first.pullAnswer r.second.rep a = p
    cases p with
    | none => rfl
    | some p => exact close_cost _ _
  intro s hs
  rw [Request.Good,d.correct s q Z hz h hs,firstCopy_image]
  rfl

theorem Aggregate.Script.spec (d : Aggregate.Script (firstCopy r) r.second f g)
    (hz : Resolves q z Z) (h : Aggregate.Separates f g z) : Spec r q Z d.dialogue := by
  refine ⟨d.schedule,?_,?_⟩
  · intro s
    let a : Option (GeneratorCoset P) :=
      s (.matching ⟨(firstCopy r).project f,r.second.project f⟩)
    change (d.next (pairAnswer f (firstCopy r) r.second d.left d.right a)).localCost s = 0
    generalize pairAnswer f (firstCopy r) r.second d.left d.right a = p
    cases p with
    | none => rfl
    | some p => exact close_cost _ _
  intro s hs
  rw [Request.Good,d.correct s q z Z hz h hs,firstCopy_image]
  rfl

end GI.Abelian.Preliminary
