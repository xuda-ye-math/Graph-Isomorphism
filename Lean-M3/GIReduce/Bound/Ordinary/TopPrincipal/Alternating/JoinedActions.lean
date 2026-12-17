import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.JoinedMotion

/-!
# The small and large actions of each numbered coordinate

Every small slot has a stationary comparison, so orbit representatives
can be chosen later. Every large slot compares with the action on
its own formal permutation and sign data.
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

abbrev joinedBigAction (j : (D.joined_atoms u L R i).Big) :=
  D.bigAction u (D.joinedLabel u L R i) (D.joinedGroup u L R i) (D.joined_fixed u L R i) j

theorem joined_large :
    SlotSplit.Fixed (D.joinedMotion u L R i) (D.joined_atoms u L R i).split
      (Equiv.refl (z.family.I ⊕ J)) (D.joined_atoms u L R i).labels
      (D.joined_atoms u L R i).J (D.joined_atoms u L R i).q (D.joinedBigAction u L R i) :=
  fun j g => D.joined_at u L R i j.val g (D.joinedBigAction u L R i j)
    (toFormal _ _ ((D.joined_atoms u L R i).q j g))
    (D.big_factor u (D.joinedLabel u L R i) (D.joinedGroup u L R i)
      (D.joined_fixed u L R i) j g)

variable (main : GI.CFSG.Factors)

abbrev joinedSmall (j : (D.joined_atoms u L R i).Small) :=
  D.smallAt u (D.joinedLabel u L R i) (D.joinedGroup u L R i) (D.joined_fixed u L R i) main j

abbrev joinedSmallAction (j : (D.joined_atoms u L R i).Small) :=
  D.smallAction u (D.joinedLabel u L R i) (D.joinedGroup u L R i)
    (D.joined_fixed u L R i) main j

theorem joined_small (j : (D.joined_atoms u L R i).Small)
    (g : SlotOrbit.Fix (D.joined_atoms u L R i).split.moving j) :
    ∃ c : Eˣ, ∀ v, (D.joinedMotion u L R i).move g.val v (.inl j.val) =
      (c : E) • (D.joinedSmallAction u L R i main j).act
        ((D.joinedSmall u L R i main j).read g) (v (.inl j.val)) :=
  D.joined_at u L R i j.val ((D.joined_atoms u L R i).split.atSmall j g)
    (D.joinedSmallAction u L R i main j) ((D.joinedSmall u L R i main j).read g)
    (D.small_factor u (D.joinedLabel u L R i) (D.joinedGroup u L R i)
      (D.joined_fixed u L R i) main j g)

theorem joined_stationary (O : SlotOrbit (D.joined_atoms u L R i).split.moving) :
    SlotOrbit.Stationary (D.joinedMotion u L R i) O
      ((D.joined_atoms u L R i).split.place (Equiv.refl (z.family.I ⊕ J)))
      (fun j => (D.joinedSmall u L R i main (O.embed j)).read)
      (fun j => D.joinedSmallAction u L R i main (O.embed j)) :=
  fun j => D.joined_small u L R i main (O.embed j)

end GI.Vector.Affine.Frame.Selection.Presentation
