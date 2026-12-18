import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Run
import GIReduce.Auxiliary.SingleExponential.SmallTable.Meet

/-!
# The local intersection as a formula

The positions are the letters in their natural order, so the outer
permutation is read from the numbered table itself. An anchor is
moved by the inverse table. With a visible bound for the number of
sets of letters the equality traversal computes the intersection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image GI.Faithful

section Letters

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

/-- The position at a rank of the natural order is the same number. -/
theorem slot_val (n : ℕ) (j : Fin (Fintype.card (Fin n))) :
    (GI.Position.Equalizer.Ordered.slot (Positions.numbers n) j).val = j.val := by
  have h := GI.Position.Equalizer.Ordered.rank (Positions.numbers n)
    (GI.Position.Equalizer.Ordered.slot (Positions.numbers n) j)
  have e : GI.Position.Equalizer.Ordered.number (Positions.numbers n)
      (GI.Position.Equalizer.Ordered.slot (Positions.numbers n) j) = j :=
    (GI.Position.Equalizer.Ordered.number (Positions.numbers n)).apply_symm_apply j
  exact ((h.trans (List.idxOf_finRange _)).symm.trans (congrArg Fin.val e))

/-- The transported outer permutation is the numbered action. -/
theorem outer_val (g : G) (j : Fin (Fintype.card (Fin s))) :
    (GI.Position.Equalizer.Ordered.outer
        (GI.Auxiliary.SingleExponential.SmallTable.pointMap R) (Positions.numbers s) g j).val =
      (R.action g (GI.Position.Equalizer.Ordered.slot (Positions.numbers s) j)).val :=
  (slot_val s _).symm.trans (congrArg Fin.val (GI.Position.Equalizer.Ordered.outer_apply
    (GI.Auxiliary.SingleExponential.SmallTable.pointMap R) (Positions.numbers s) g j))

/-- Two elements move an anchor alike exactly when their inverses agree at its letter. -/
theorem anchor_iff (x : Fin s) (g h : G) :
    (GI.Position.Batches.domains (GI.Auxiliary.SingleExponential.SmallTable.pointMap R)).act
        (GI.Position.Batches.anchor Unit x) g =
      (GI.Position.Batches.domains (GI.Auxiliary.SingleExponential.SmallTable.pointMap R)).act
        (GI.Position.Batches.anchor Unit x) h ↔
    ((R.action g)⁻¹ x).val = ((R.action h)⁻¹ x).val := by
  rw [GI.Position.Batches.anchor_apply, GI.Position.Batches.anchor_apply, Prod.mk.injEq]
  exact ⟨fun k => congrArg Fin.val k.1, fun k => ⟨Fin.ext k, rfl⟩⟩

open Classical in
/-- The listed model whose positions and points are the letters. -/
abbrev letterModel : GI.RAM.QuarticProjection.Listed.Model :=
  GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM.numbered (Positions.numbers s)
    (GI.Auxiliary.SingleExponential.SmallTable.pointDomain R) R.action R.injective

open Classical in
theorem letterModel_outer :
    GI.RAM.QuarticProjection.Listed.Spread.Outer (letterModel R) :=
  ⟨(Fintype.card_fin s).le, fun (g : G) (j : Fin (Fintype.card (Fin s))) =>
    (congrArg (fun x => (R.action g x).val)
      (Fin.ext (slot_val s j) :
        GI.Position.Equalizer.Ordered.slot (Positions.numbers s) j =
          Fin.castLE (Fintype.card_fin s).le j)).symm.trans (outer_val R g j).symm⟩

end Letters

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i))

open Classical in
/-- Equality of the images of an anchor is read from the two inverse tables. -/
theorem anchor_matches (hs : Num Γ s) (j : ∀ i, Fin (Fintype.card (Fin (s i))))
    (hj : Num Γ (fun i => (j i).val)) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => (letterModel (R i)).R.action)
      (fun i => (letterModel (R i)).R.anchor (j i)) (fun i => (letterModel (R i)).u) := by
  intro β Δ e r he g h hg hh
  let t := fun z => GI.Position.Equalizer.Ordered.slot (Positions.numbers (s (e z))) (j (e z))
  have hd : Num Δ (fun z => s (e z)) := hs.pull e r he
  have ht : Num Δ (fun z => (t z).val) :=
    (hj.pull e r he).congr (fun z => (slot_val _ _).symm)
  apply (GI.RAM.QuarticProjection.Listed.Anchor.equal ((hg.inv hd).apply (j := t) ht)
    ((hh.inv hd).apply (j := t) ht)).congr
  intro z
  exact congrArg bit (propext (anchor_iff (R (e z)) (t z) (g z) (h z)).symm)

open Classical in
/-- The data read by the equality traversal on the letters. -/
theorem letterModel_visible (hs : Num Γ s) (hc : ∃ B, Num Γ B ∧ ∀ i, 2 ^ s i ≤ B i) :
    GI.RAM.QuarticProjection.Listed.Visible Γ (fun i => letterModel (R i)) := by
  have hq : Num Γ (fun i => Fintype.card (Fin (s i))) :=
    hs.congr (fun i => (Fintype.card_fin (s i)).symm)
  have hy : Num Γ (fun i => Fintype.card (Fin (s i) × Unit)) :=
    hs.congr (fun i => by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one])
  obtain ⟨B, hB, hb⟩ := hc
  refine ⟨hs, hq, hy, ⟨B, hB, fun i => ?_⟩,
    GI.RAM.QuarticProjection.Listed.Spread.visible _ (fun i => letterModel_outer (R i)) hq, ?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (Fintype.card_fin (s i)).le).trans (hb i)
  · intro β Δ e inc j hj
    exact anchor_matches (fun b => R (e b)) (hs.weaken inc) j hj

open Classical in
/-- The local intersection is a formula in the two numbered cosets. -/
theorem meet_word (hs : Num Γ s) (hc : ∃ B, Num Γ B ∧ ∀ i, 2 ^ s i ≤ B i)
    (a b : ∀ i, GeneratorCoset (G i))
    (ha : Word Γ (fun i => GI.RAM.ShortRead.Pullback.coset (R i).action (a i)))
    (hb : Word Γ (fun i => GI.RAM.ShortRead.Pullback.coset (R i).action (b i))) :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (R i).action
      (GI.Auxiliary.SingleExponential.SmallTable.meet (R i) (a i) (b i))) :=
  GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM.solve
    (fun i => Positions.numbers (s i))
    (fun i => GI.Auxiliary.SingleExponential.SmallTable.pointDomain (R i))
    (fun i => (R i).action) (fun i => (R i).injective) (fun i => ⟨a i, b i⟩) ha hb
    (fun i => GI.Auxiliary.SingleExponential.SmallTable.pointMap_injective (R i))
    (letterModel_visible R hs hc)

end GI.RAM.Auxiliary.SingleExponential.SmallTable
