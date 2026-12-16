import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Observed
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SmallGroup

/-!
# Small local groups on the actual coordinate spaces

A stationary small slot uses its formal letter image if it has a
natural alternating model. Otherwise its automorphism image acts
on the full fourth tensor. The comparison uses the very same local
group and reading as the small-group size certificate.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates GI.Vector.Source.Atoms

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (u : S.Actions) (a : (S.simpleSlots u).Label)
    (H : Subgroup N.G) (hf : ∀ g : H, (S.simpleSlots u).labels.act a g.val = a)

open scoped Classical in
def intact (i : z.family.I) (hi : ¬z.isAlternating i) :
    Normalized E (z.localAut i).range (S.spaceAt u a i) :=
  ((S.simpleSlots u).optional i).plainAction (a i) hi
    (S.plain i (Function.surjInv (z.localAut i).rangeRestrict_surjective)
      (Function.rightInverse_surjInv _))

theorem intact_factor (i : z.family.I) (hi : ¬z.isAlternating i)
    (g : SlotOrbit.Fix (z.motion H) i) :
    ∃ c : Eˣ, ∀ v, S.projectAt u a i (S.fixedAt H i g v) =
      (c : E) • (S.intact u a i hi).act ((z.localAut i).rangeRestrict (SlotOrbit.up z.π H i g))
        (S.projectAt u a i v) := by
  classical
  exact ((S.simpleSlots u).optional i).plain_factor (a i) hi _
    ((z.localAut i).rangeRestrict (SlotOrbit.up z.π H i g))
    (S.fixedLift i (SlotOrbit.up z.π H i g))
    (S.plain_factor i (Function.surjInv (z.localAut i).rangeRestrict_surjective)
      (Function.rightInverse_surjInv _) _)

variable [DecidableEq z.family.I] (main : GI.CFSG.Factors)
    (j : (S.atoms u a H hf).Small)

abbrev smallAt := (S.atoms u a H hf).smallGroup main (fun _ => id) j

def supported (L : (S.atoms u a H hf).GroupAt j) :=
  {T : Normalized E L.L (S.spaceAt u a j.val) //
    ∀ g : SlotOrbit.Fix (S.atoms u a H hf).split.moving j,
      ∃ c : Eˣ, ∀ v, S.projectAt u a j.val
        (S.fixedAt H j.val ((S.atoms u a H hf).split.atSmall j g) v) =
          (c : E) • T.act (L.read g) (S.projectAt u a j.val v)}

def supportAt : S.supported u a H hf j (S.smallAt u a H hf main j) := by
  unfold smallAt
  by_cases h : (S.atoms u a H hf).C j.val
  · erw [AtomLabel.smallGroup_atomic _ _ _ _ h]
    exact ⟨S.observed u a H hf j.val h,fun g =>
      S.observed_factor u a H hf j.val h ((S.atoms u a H hf).split.atSmall j g)⟩
  erw [AtomLabel.smallGroup_plain _ _ _ _ h]
  exact ⟨S.intact u a j.val h,fun g =>
    S.intact_factor u a H j.val h ((S.atoms u a H hf).split.atSmall j g)⟩

abbrev smallAction := (S.supportAt u a H hf main j).val

theorem small_factor (g : SlotOrbit.Fix (S.atoms u a H hf).split.moving j) :
    ∃ c : Eˣ, ∀ v, S.projectAt u a j.val
      (S.fixedAt H j.val ((S.atoms u a H hf).split.atSmall j g) v) =
        (c : E) • (S.smallAction u a H hf main j).act
          ((S.smallAt u a H hf main j).read g) (S.projectAt u a j.val v) :=
  (S.supportAt u a H hf main j).property g

end GI.Vector.Affine.Frame.Selection.Presentation
