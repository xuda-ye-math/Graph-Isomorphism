import GIReduce.Bound.Small.Faithful
import GIReduce.Table.Question

/-!
# Intersections on the numbered points

Every numbered point is a position with a trivial local group. The
equality traversal visits subsets of these points only, and no group
order is charged. The same procedure answers every wreath question,
with the blocks and their contents as the points.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.SmallTable

open GI.Faithful GI.Tables GI.Position GI.Position.Equalizer

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

/-- The numbered action with a trivial group at each point. -/
def pointMap : G →* Wreath Unit (Fin s) where
  toFun g := ⟨fun _ => 1, R.action g⟩
  map_one' := Wreath.ext (Subsingleton.elim _ _) (map_one R.action)
  map_mul' g h := Wreath.ext (Subsingleton.elim _ _) (map_mul R.action g h)

theorem pointMap_outer (g : G) : (pointMap R g).outer = R.action g := rfl

theorem pointMap_injective : Function.Injective (pointMap R) :=
  fun _ _ h => R.injective (congrArg Wreath.outer h)

/-- One anchor for each numbered point. -/
def pointDomain : GI.Position.Batches.Domain (pointMap R) (Fin s × Unit) :=
  GI.Position.Batches.Domain.regularDomain (pointMap_injective R) (List.finRange s) [()]
    List.mem_finRange (by simp)

open Classical in
/-- The intersection of two cosets by the equality traversal. -/
def meet (a b : GeneratorCoset G) : Option (GeneratorCoset G) :=
  intersect (pointDomain R) (Positions.numbers s) ⟨a, b⟩

open Classical in
theorem meet_exact (a b : GeneratorCoset G) :
    (GeneratorCoset.interpret (meet R a b)).solutions = a.solutions ∩ b.solutions :=
  intersect_exact (pointDomain R) (Positions.numbers s) ⟨a, b⟩ (pointMap_injective R)

open Classical in
theorem meet_short (a b : GeneratorCoset G) {z : GeneratorCoset G} (h : meet R a b = some z) :
    z.generators.length ≤ s ^ 2 :=
  (Positions.short (pointDomain R) (Positions.numbers s) ⟨a, b⟩ R.action R.injective h).trans_eq
    (by rw [Nat.card_fin])

/-- The local reply to a wreath question. -/
def reply (q : Question d G) : q.Reply :=
  meet (q.problem.group (addAuxiliary R q.extra)) q.problem.left q.problem.right

theorem reply_good (q : Question d G) : q.Good s (reply R q) :=
  And.intro (meet_exact _ _ _) (fun _ h => meet_short _ _ _ h)

end GI.Auxiliary.SingleExponential.SmallTable
