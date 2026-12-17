import GIMachine.Quartic.Affine.LabelStep.Result
import GIMachine.Quartic.Affine.Principal.Inspection

/-!
# Checking the label branch of the layer inspection

The emitted restriction uses the stabilizer of the specified label,
and the projection row is the original label applied to every parent
spanning vector. The leading success bit is included in the test.
-/

namespace GI.Verification.QuarticAffineLabelStepAudit

open GI.RAM GI.RAM.Formula GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {B : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}
    [∀ a, Fintype (Label (B a))] [∀ a, Nontrivial (Label (B a))]
    [∀ a, DecidableEq (Label (B a))] [∀ a, DecidableEq (P a)]

theorem inspection (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hd : ∀ a, (M a).action.Normalizes (B a)) (b : ∀ a, Label (B a))
    (hle : ∀ a, (M a).action.intertwiners ⊤ ≤ B a)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension)
    (hc : Num Γ (fun a => Fintype.card (Label (B a))))
    (hb : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (b a).val.val)) :
    Word Γ (fun a => inspectCode (u a) (B := B a)
      (.restrict (Frame.labelStep (hd a) (b a) (hle a) (hs a) (hn a)))) :=
  (Word.bit Γ true).append (labelStep h v hd b hle hs hn hc hb).write

#print axioms LabelStep.same
#print axioms LabelStep.check
#print axioms LabelStep.stabilizer
#print axioms LabelStep.image_eq
#print axioms LabelStep.action
#print axioms LabelStep.transfer
#print axioms LabelStep.part_rows
#print axioms labelStep
#print axioms inspection

end GI.Verification.QuarticAffineLabelStepAudit
