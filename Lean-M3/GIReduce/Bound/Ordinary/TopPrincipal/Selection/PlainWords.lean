import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.AutomorphismTest
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.WordImage

/-!
# A word presentation of an uncompressed stationary slot

Keep the original slot stabilizer modulo the commutator test. Its
elements can be compared and listed without accessing equality on
abstract automorphisms. The identification with the local image
preserves the stationary reading used for the projective maps.
-/

namespace GI.Vector.Affine.Frame.Selection

open GI.Vector.Coordinates GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {A : N.Packing K a R} {z : Selection A} {H : Subgroup N.G}
    (D : z.AtomLabel H)

theorem localAut_small (z : Selection A) (main : GI.CFSG.Factors)
    (i : z.family.I) (hi : ¬ Simple.NaturalAlternating (z.family.T i)) :
    Nat.card (z.localAut i).range ≤ 2 ^ (100000 * (adaptive d N.dimension).r ^ 2) :=
  z.uncompressed main i hi ⟨(z.localAut i).range,MonoidHom.id _,Function.surjective_id⟩

namespace AtomLabel

variable [DecidableEq z.family.I] (main : GI.CFSG.Factors)
    (i : D.Small) (hi : ¬ Simple.NaturalAlternating (z.family.T i.val))
    (s : List (z.family.U i.val)) (hs : listGroup s = ⊤)

noncomputable def wordPlain : D.GroupAt i where
  L := z.slotStabilizer i.val ⧸ (z.localAut i.val).ker
  dec := WordImage.dec _ _ (z.localAutTest_iff i.val s hs)
  read := (QuotientGroup.mk' (z.localAut i.val).ker).comp
    ((SlotOrbit.up z.π H i.val).comp (D.split.atSmall i))
  source :=
    let e := QuotientGroup.quotientKerEquivRange (z.localAut i.val)
    ⟨(z.localAut i.val).range,e.symm.toMonoidHom,e.symm.surjective⟩
  size := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (z.localAut i.val)).toEquiv]
    exact z.localAut_small main _ hi
  roster := WordImage.roster _ _ (z.localAutTest_iff i.val s hs)
    (z.slotGens i.val) (2 ^ (100000 * (adaptive d N.dimension).r ^ 2))
  full := WordImage.full _ _ _ _ _ (z.slotGens_top i.val) (z.localAut_small main _ hi)

noncomputable def wordIso :
    (D.wordPlain main i hi s hs).L ≃* (D.plain main i hi).L :=
  QuotientGroup.quotientKerEquivRange (z.localAut i.val)

theorem wordIso_read (g : SlotOrbit.Fix D.split.moving i) :
    D.wordIso main i hi s hs ((D.wordPlain main i hi s hs).read g) =
      (D.plain main i hi).read g := rfl

theorem wordPlain_length :
    (D.wordPlain main i hi s hs).roster.length ≤ 2 ^ (100000 * (adaptive d N.dimension).r ^ 2) := by
  have h := WordImage.length (z.localAut i.val) (z.localAutTest i.val s)
    (z.localAutTest_iff i.val s hs) (z.slotGens i.val)
    (2 ^ (100000 * (adaptive d N.dimension).r ^ 2))
    (z.slotGens_top i.val) (z.localAut_small main i.val hi)
  unfold wordPlain
  dsimp only
  exact h

include hi main in
theorem short_words :
    ∃ t : List (z.family.U i.val), ∃ ht : listGroup t = ⊤,
      t.length ≤ Fintype.card P ^ 2 ∧
      (D.wordPlain main i hi t ht).roster.length ≤ 2 ^ (100000 * (adaptive d N.dimension).r ^ 2) ∧
      ∀ g : SlotOrbit.Fix D.split.moving i,
        D.wordIso main i hi t ht ((D.wordPlain main i hi t ht).read g) =
          (D.plain main i hi).read g := by
  obtain ⟨t,ht,hl⟩ := z.liftGenerators i.val
  exact ⟨t,ht,hl,D.wordPlain_length main i hi t ht,D.wordIso_read main i hi t ht⟩

end AtomLabel
end GI.Vector.Affine.Frame.Selection
