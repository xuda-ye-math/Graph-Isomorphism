import GIReduce.Bound.Ordinary.TopPrincipal.Selection.BranchGens
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Subfamily

/-!
# Compressed coordinates and their actual low-index branches

The first test lifts an arbitrary tuple of even permutations through
the executable section. The second starts from unrestricted generators
of the slot group. The last test starts from a traced packing and a
possibly correlated action on the fixed large slots.
-/

namespace GI.Verification.SourceAtomsAudit

open Equiv GI.Vector.Source.Atoms GI.Vector.Affine
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

section Local

variable {n : ℕ} (B : Fin 4 → Finset (Fin n)) (J : Subgroup (Perm (Fin n)))

theorem lift_product (hJ : alternatingGroup (Fin n) ≤ J) (t : Product B) :
    ∃ g : stabilizer B J, ∃ hg : toFormal B J g ∈ retained B J,
      retainedEquiv B J hJ ⟨toFormal B J g,hg⟩ = t := by
  let a := (retainedEquiv B J hJ).symm t
  refine ⟨numberedSection B J hJ a.val,?_⟩
  rw [numberedSection_right B J hJ a.val]
  exact ⟨a.property,(retainedEquiv B J hJ).apply_symm_apply t⟩

theorem small_image {h d m : ℕ} (s : List (Perm (Fin n))) (hs : listGroup s = J)
    (hc : ∀ i, n.choose (B i).card ≤ h ^ 32)
    (hw : 2 ^ (letters B).card ≤ (adaptive d m).d + 2) :
    listGroup (generators B s) = stabilizer B J ∧
    (generators B s).length ≤ h ^ 128 * (2 * s.length) ∧
    (localList B J s hs).Nodup ∧
    (∀ g, g ∈ localList B J s hs) ∧
    (localList B J s hs).length ≤ 2 ^ (100000 * (adaptive d m).r ^ 2) := by
  refine ⟨generators_eq B J s hs,generators_length B s ?_,localList_nodup B J s hs,
    localList_full B J s hs,localList_length B J s hs hw⟩
  simpa only [Fintype.card_fin] using hc

end Local

theorem traced_branch {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    (z : Frame.Selection B) (hs : N.action.Simple) (hn : 0 < N.dimension)
    {H I : Type} [Group H] [Finite H] [Fintype I] [DecidableEq I]
    (e : I ↪ z.family.I) {Ω : I → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)]
    (X : ∀ i, Fin 4 → Finset (Ω i)) (J : ∀ i, Subgroup (Perm (Ω i)))
    (f : H →* Perm I) (q : ∀ i, f.ker →* formal (X i) (J i))
    (s : List H) (ht : listGroup s = ⊤)
    {h : I → ℕ} (hh : ∀ i, h i ^ 2 ≤ N.action.slotDegree (z.family.U (e i)))
    (hl : ∀ i, (adaptive d N.dimension).d+2 < 2 ^ (letters (X i)).card)
    (hb : ∀ i j, 2 ^ (X i j).card ≤ h i ^ 32) :
    (branch X J f q).index ≤ N.dimension ^ 838 ∧
      2 ^ Fintype.card (Σ i, RetainedLetters (X i)) ≤ N.dimension ^ 128 ∧
      (∀ g, chosen X J f q g = true ↔ g ∈ branch X J f q) ∧
      listGroup (branchGens X J f q s ht) = ⊤ ∧
      (branchGens X J f q s ht).length ≤ N.dimension ^ 838 * (2 * s.length) ∧
      (branchTails X J f q s).length ≤ N.dimension ^ 838 ∧
      GI.Position.Batches.Covers (branch X J f q) (branchTails X J f q s) := by
  obtain ⟨hi,hr⟩ := z.compressed e X J f q hs hn hh hl hb
  have hc := branchCap_bound X (z.count_subfamily e) hl hb (z.dimensions e hs hn hh)
  have hu := branchTails_spec X J f q s ht
  exact ⟨hi,hr,chosen_iff X J f q,branchGens_top X J f q s ht,
    (branchGens_length X J f q s ht).trans (Nat.mul_le_mul_right _ hc),
    hu.1.trans hc,hu.2⟩

#print axioms lift_product
#print axioms small_image
#print axioms traced_branch
#print axioms GI.Vector.Source.Atoms.ker_support
#print axioms GI.Vector.Source.Atoms.retained_index
#print axioms GI.Vector.Source.Atoms.retainedEquiv
#print axioms GI.Vector.Source.Atoms.section_right
#print axioms GI.Vector.Source.Atoms.formal_section
#print axioms GI.Vector.Source.Atoms.transporter_some
#print axioms GI.Vector.Source.Atoms.transporter_none
#print axioms GI.Vector.Affine.Frame.Selection.embeds
#print axioms GI.Vector.Affine.Frame.Selection.uncompressed
#print axioms GI.Vector.Affine.Frame.Selection.compressed

end GI.Verification.SourceAtomsAudit
