import GIReduce.LogSquared.Classical.Lift
import GITheory.LogSquared.Classical.Unique

/-!
# An order-polynomial dialogue that recovers the unique lift

The input list is in any prescribed order. The section does not enter
the dialogue. Its sole role is to prove the existence of a lift.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Words

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Fintype G] [DecidableEq G] [Group J]
    [DecidableEq (V ≃ₗ[K] V)] (Q : ProjectiveRight K J V) (π : G →* J)

def Recovers (s : List G) (ρ : G →* (V ≃ₗ[K] V)) : Prop :=
  (∀ g, Align Q π g (ρ g)) ∧
  (∀ g B, (g,B) ∈ reconstruct Q π s ↔ B = ρ g) ∧
  ((reconstruct Q π s).map Prod.fst).Nodup ∧
  (reconstruct Q π s).length ≤ Fintype.card G ∧
  ∀ r : G → (V ≃ₗ[K] V), (∀ g, Align Q π g (r g)) →
    PermutationProgram.Computes firstAction (walk (s.map (tag r)))
      (reconstruct Q π s) (17*(Fintype.card G)^5)

theorem recovers [Group.IsPerfect G] (hs : Splits Q π)
    (s : List G) (hall : ∀ g, g ∈ s) (hlen : s.length = Fintype.card G) :
    ∃! ρ, Recovers Q π s ρ := by
  obtain ⟨ρ,hρ,hread,hnd,hsize⟩ := reconstruct_spec Q π hs s hall
  refine ⟨ρ,⟨hρ,hread,hnd,hsize,?_⟩,fun τ hτ => unique hτ.1 hρ⟩
  intro r hr
  have ht (g : G) : Align Q π g (raw Q π g) := ⟨1,fun x => by simp [raw]⟩
  exact (walk_bound r s hlen).replace (independent hr ht hρ s)

end GI.LogSquared.Classical.Natural
