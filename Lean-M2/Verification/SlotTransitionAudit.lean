import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalSource
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.ReadLetters
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotRoster
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.PlainWords
import GIReduce.Bound.Ordinary.Elementary.Coordinates.Selected

/-!
# From a fixed label to the large and small stationary groups

The large-slot test uses the fixed label and the actual subgroup.
The moving slots are charged to distinct factors even after grouping
the local actions by orbit representatives.
-/

namespace GI.Verification.SlotTransitionAudit

open GI.Vector.Coordinates GI.Vector.Affine GI.Vector.Source.Atoms
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {A : N.Packing K a R} {z : Frame.Selection A} {H : Subgroup N.G}

theorem selected {E : Type} [Field E] [Algebra N.powerBase.K E]
    (D : z.Presentation E) (u : D.Actions) (b : (D.simpleSlots u).Label)
    (hf : ∀ g : H, (D.simpleSlots u).labels.act b g.val = b)
    (hs : N.action.Simple) (hn : 0 < N.dimension) :
    let L := D.atoms u b H hf
    L.subgroup.index ≤ N.dimension ^ 838 ∧
    2 ^ Fintype.card (Σ i, RetainedLetters (L.labels i)) ≤ N.dimension ^ 128 ∧
    (∀ i, alternatingGroup (L.lettersAt i) ≤ L.J i) ∧
    (∀ g : L.subgroup, ∀ i : L.Big, z.π g.val.val i.val = i.val) := by
  intro L
  obtain ⟨hu,hv⟩ := D.atom_charges u b H hf hs hn
  exact ⟨hu,hv,L.hJ,L.fixed⟩

variable [DecidableEq z.family.I] (D : z.AtomLabel H)
    (main : GI.CFSG.Factors) (hC : ∀ i, ¬ D.C i →
      ¬ Simple.NaturalAlternating (z.family.T i))

theorem moving (s : List H) (hs : listGroup s = ⊤)
    (xs : List D.Small) (hxs : ∀ x, x ∈ xs) :
    let O := SlotOrbit.scan D.split.moving s hs xs hxs
    let Q := fun j : O.Rep => D.smallGroup main hC (O.embed j)
    (∀ x, IsSection (MulAut (z.family.T (D.smallSlot x)))
      (LocalProduct.groups (fun j => (Q j).L) (O.kind x))) ∧
    (∀ j, Nat.card (LocalProduct.groups (fun j => (Q j).L) j) ≤
      2 ^ (100000 * (adaptive d N.dimension).r ^ 2)) ∧
    (∀ j g, g ∈ (Q j).roster) ∧
    (∀ g x, O.kind (D.split.moving g x) = O.kind x) := by
  intro O Q
  exact ⟨D.localProduct_source O Q,D.localProduct_size O Q,fun j => (Q j).full,O.kind_stable⟩

#print axioms selected
#print axioms moving
#print axioms SlotOrbit.scan
#print axioms SlotOrbit.transitions
#print axioms Frame.Selection.localPerm_apply
#print axioms Frame.Selection.localPerm_numbered
#print axioms Frame.Selection.AtomLabel.u_apply
#print axioms Frame.Selection.AtomLabel.factors
#print axioms Frame.Selection.AtomLabel.localSource
#print axioms Frame.Selection.liftGenerators
#print axioms Frame.Selection.localAut_same
#print axioms Frame.Selection.AtomLabel.short_words
#print axioms WordImage.full
#print axioms LetterSearch.matches_iff
#print axioms LetterSearch.fromGraph_eq
#print axioms Frame.Selection.naturalTarget_word
#print axioms Frame.Selection.short_letter_graph
#print axioms Frame.Selection.exists_slots
#print axioms Frame.Selection.AtomLabel.letter_input
#print axioms Frame.Selection.AtomLabel.positions_full
#print axioms Frame.Selection.AtomLabel.positions_nodup
#print axioms Frame.Selection.AtomLabel.positions_power

end GI.Verification.SlotTransitionAudit
