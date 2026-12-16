import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Small
import GIReduce.Bound.Ordinary.Elementary.Coordinates.Matrix

/-!
# Comparing a stationary action in the joined tensor

The projection square for the numbered coordinate reduces at a
selected slot to the square for the moving fourth-power projection.
The other slots can be arbitrary fixed abelian coordinates.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates GI.Vector.Source.Atoms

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

theorem joined_projection (x : z.family.I) (g : D.joinedGroup u L R i)
    (v : FourthPower.Space E (D.V (z.π g.val x))) :
    (D.joinedMotion u L R i).lift g (.inl x)
        (D.projectAt u (D.joinedLabel u L R i) (z.π g.val x) v) =
      D.projectAt u (D.joinedLabel u L R i) x (fourth E (D.lift g.val x) v) := by
  let T := D.joined u L R
  exact T.fixed_slot (T.family.numbering i) (T.family.stabilizer T.family.numbering i g)
    (.inl x) v

theorem joined_at (x : z.family.I)
    (g : SlotOrbit.Fix (z.motion (D.joinedGroup u L R i)) x)
    {G : Type} [Group G] (T : Normalized E G (D.spaceAt u (D.joinedLabel u L R i) x)) (t : G)
    (ht : ∃ c : Eˣ, ∀ v, D.projectAt u (D.joinedLabel u L R i) x
      (D.fixedAt (D.joinedGroup u L R i) x g v) =
      (c : E) • T.act t (D.projectAt u (D.joinedLabel u L R i) x v)) :
    ∃ c : Eˣ, ∀ v, (D.joinedMotion u L R i).move g.val v (.inl x) =
      (c : E) • T.act t (v (.inl x)) := by
  obtain ⟨c,hc⟩ := D.stationary_at u (D.joinedLabel u L R i) (D.joinedGroup u L R i) x g
    ((D.joinedMotion u L R i).lift g.val (.inl x)) (D.joined_projection u L R i x g.val) T t ht
  exact ⟨c,fun v => hc (fun k => v (.inl k))⟩

end GI.Vector.Affine.Frame.Selection.Presentation
