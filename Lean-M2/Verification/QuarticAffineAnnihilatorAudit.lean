import GIMachine.Quartic.Affine.Annihilator.Result

/-!
# Audit of the projective annihilator test

The check transports a source annihilator by an arbitrary ambient
element. Neither simplicity of the module nor nonzero vectors are
required for this equality test.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Annihilator.Audit

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

include h in
theorem transported (g : ∀ a, (M a).G) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests ((M a).action.act (g a) (v a))))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a))) :
    Num Γ (fun a => bit ((M a).action.adjoint.subspaces.act ((M a).action.annihilator (v a))
      (g a) = (M a).action.annihilator (w a))) := by
  apply (equal h (fun a => (M a).action.act (g a) (v a)) w hv hw).congr
  intro a
  rw [(M a).action.move_annihilator]

#print axioms evaluations
#print axioms rows
#print axioms equal
#print axioms transported

end GI.RAM.First.Quartic.Inflation.Affine.Annihilator.Audit
