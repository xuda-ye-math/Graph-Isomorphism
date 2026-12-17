import GIReduce.Bound.Ordinary.Elementary.Coordinates.Matrix

/-!
# The fixed lines and actual slot dimensions at a numbered label

Each additional fixed slot already has output field E. The moving
slot charges use their original matrix sizes, irrespective of the
dimensions of the alternating quotients.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates Module

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d b R₀ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R₀}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (D : z.Presentation E) {J : Type} {W : J → Type}
    [∀ j, AddCommGroup (W j)] [∀ j, Module E (W j)]
    [∀ j, Module.Finite E (W j)] [Fintype J] [DecidableEq J]
    [DecidableEq z.family.I] {σ : ∀ j, Normalized E N.G (W j)}
    (u : D.Actions) (L : ∀ j, LineBasis (projectiveFour (σ j).toProjectiveRight))
    (R : Join.Realization (D.combined W) D.motion σ
      (FourthPower.change E N.powerBase.representation))
    (i : D.joinedNumber u L R)

def joined_line (j : J) :
    (D.joined u L R).numberedSlot i (.inr j) ≃ₗ[E] E := LinearEquiv.refl E E

theorem joined_size (j : (D.joined_atoms u L R i).Big) :
    D.n j.val ^ 2 ≤ N.action.slotDegree (z.family.U j.val) := (D.hd _).le

theorem joined_retained (j : (D.joined_atoms u L R i).Big) (k : Fin 4) :
    2 ^ ((D.joined_atoms u L R i).labels j k).card ≤ D.n j.val ^ 32 := by
  have h := (D.simpleSlots u).retained (D.joinedLabel u L R i) j.val
    ((D.joined_atoms u L R i).compressed j) k
  change _ ≤ finrank E (Fin (D.n j.val) → E) ^ 32 at h
  rw [finrank_pi,Fintype.card_fin] at h
  exact h

end GI.Vector.Affine.Frame.Selection.Presentation
