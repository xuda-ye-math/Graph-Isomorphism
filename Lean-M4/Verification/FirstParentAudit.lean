import Isomorphism.First.Caller.Parent.Program

/-!
# Parent-map projection audit

The example uses unsorted labels with two points in each fiber.
A column exchanging the fibers is repeated. The verified header
must retain both copies and the intervening identity column.
-/

namespace GI.Verification.FirstParentAudit

open GI.RAM GI.Tables GI.RAM.First.Parent GI.Graph.FirstPlans.Frame.Layers

def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def exchange : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

def exampleData : Data :=
  ⟨⟨2,4,[(swapTwo,exchange),(1,1),(swapTwo,exchange)],fun _ _ => none⟩,
    2,fun i => (i.val+1)%2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem checked_example :
    exampleData.upper =
      First.Request.header [(swapTwo,swapTwo),(1,1),(swapTwo,swapTwo)] := by
  decide

theorem run {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Faithful.Numbered d s G) (p : Layer ρ σ) (c : Cells G n)
    (k : ℕ) (u : State) (lo : First.low u) (hi : First.high k u) :
    RunsTo (parent.program k) (u.set 0 (source R p c))
      (u.set 0 (First.Request.header (R.gens.map (R.action.prod σ.toPerm)) ++ source R p c))
      (parent.A k * ((source R p c).length+2)^parent.b) :=
  parent.run k R p c u lo hi

#print axioms checked_example
#print axioms locate_spec
#print axioms Data.program_exists
#print axioms parent_image
#print axioms parent_header
#print axioms parent_program
#print axioms run

end GI.Verification.FirstParentAudit
