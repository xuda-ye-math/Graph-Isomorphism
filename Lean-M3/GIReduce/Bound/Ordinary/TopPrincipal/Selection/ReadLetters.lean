import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LetterGraph
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.AutomorphismTest

/-!
# Exact letter shifts of the traced simple factors

A short list in a lifted factor supplies the paired natural images.
On the target side the generator is conjugated in the original
permutation cover. Sifting and a cubic table recover precisely the
letter map used by the four-copy scheme.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

open GI.Vector.Coordinates.LetterSearch GI.Tables.Label.Decode

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K a R}
    (z : Selection A) (g : N.G) (i j : z.family.I) (h : z.π g i = j)
    (hi : z.isAlternating i) (hj : z.isAlternating j)

def naturalImage (i : z.family.I) (hi : z.isAlternating i) :
    z.family.U i →* Alt hi.choose :=
  (z.letterModel i hi).toMonoidHom.comp (z.family.slot i).π

theorem naturalImage_surjective (i : z.family.I) (hi : z.isAlternating i) :
    Function.Surjective (z.naturalImage i hi) :=
  (z.letterModel i hi).surjective.comp (z.family.slot i).onto

theorem naturalImage_degree (i : z.family.I) (hi : z.isAlternating i) : hi.choose ≤ d :=
  Simple.alt_degree_le ((by decide : 3 ≤ 7).trans hi.choose_spec.1) (z.letterModel i hi)
    (z.embeds i)

def naturalTarget : z.family.U j →* Alt hi.choose :=
  (z.naturalImage i hi).comp (z.slotEquivAt g i j h).symm.toMonoidHom

theorem naturalTarget_eq (x : z.family.U j) :
    z.naturalTarget g i j h hi x =
      z.letterQuotient g i j h hi hj (z.naturalImage j hj x) := by
  obtain ⟨u,rfl⟩ := (z.slotEquivAt g i j h).surjective x
  change z.letterModel i hi ((z.family.slot i).π ((z.slotEquivAt g i j h).symm _)) =
    z.letterQuotient g i j h hi hj (z.letterModel j hj ((z.family.slot j).π _))
  rw [MulEquiv.symm_apply_apply,← factorEquivAt_apply,letterQuotient,MulEquiv.trans_apply,
    MulEquiv.trans_apply,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

theorem naturalTarget_word (x : z.family.U j) :
    ((z.slotEquivAt g i j h).symm x).val = g⁻¹ * x.val * g := by
  obtain ⟨u,rfl⟩ := (z.slotEquivAt g i j h).surjective x
  rw [MulEquiv.symm_apply_apply,slotEquivAt_val]
  group

variable (s : List (z.family.U j)) (hs : listGroup s = ⊤)

def letterPairs : List (Alt hi.choose × Alt hj.choose) :=
  s.map ((z.naturalTarget g i j h hi).prod (z.naturalImage j hj))

include hs in
theorem letterPairs_eq : listGroup (z.letterPairs g i j h hi hj s) =
    equalPairs (MonoidHom.id _) (z.letterQuotient g i j h hi hj).toMonoidHom :=
  graph_of_images s _ _ hs (z.naturalImage_surjective j hj) (z.naturalTarget_eq g i j h hi hj)

theorem letterPairs_length : (z.letterPairs g i j h hi hj s).length = s.length :=
  List.length_map _

include hs in
theorem readLetters :
    fromGraph hj.choose_spec.1 hi.choose_spec.1 (z.letterPairs g i j h hi hj s)
      (z.letterPairs_eq g i j h hi hj s hs) = z.letterMove g i j h hi hj :=
  fromGraph_eq _ _ _ _ _ (z.letterMove_equiv g i j h hi hj)

include hs in
theorem triple_bound : (graphTable (z.letterPairs g i j h hi hj s)).length ≤ d ^ 3 := by
  rw [graphTable_eq _ (z.letterPairs_eq g i j h hi hj s hs),table_length]
  exact Nat.pow_le_pow_left (z.naturalImage_degree j hj) _

theorem short_letter_graph :
    ∃ l : List (Alt hi.choose × Alt hj.choose),
    ∃ hl : listGroup l = equalPairs (MonoidHom.id _) (z.letterQuotient g i j h hi hj).toMonoidHom,
      l.length ≤ Fintype.card P ^ 2 ∧ (graphTable l).length ≤ d ^ 3 ∧
      fromGraph hj.choose_spec.1 hi.choose_spec.1 l hl = z.letterMove g i j h hi hj := by
  obtain ⟨t,ht,hl⟩ := z.liftGenerators j
  exact ⟨_,z.letterPairs_eq g i j h hi hj t ht,(z.letterPairs_length g i j h hi hj t).le.trans hl,
    z.triple_bound g i j h hi hj t ht,z.readLetters g i j h hi hj t ht⟩

end GI.Vector.Affine.Frame.Selection
