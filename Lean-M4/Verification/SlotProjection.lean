import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Normalized

/-!
# Local actions and projection audit
-/

namespace GI.Verify.SlotProjection

open GI.Vector.Affine.Frame GI.Vector.Coordinates GI.FiniteAlgebra

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (i : z.family.I)

theorem alternating (he : IsField (N.action.intertwiners ⊤)) {Ω : Type}
    [Fintype Ω] [DecidableEq Ω] (e : z.family.T i ≃* alternatingGroup Ω)
    (h7 : 7 ≤ Nat.card Ω) :
    ∃ (A : S.Actions) (full : alternatingGroup Ω ≤ (z.localPerm i e h7).range)
      (τ : ProjectiveRight E (z.localPerm i e h7).range (S.V i)),
      (∀ t : alternatingGroup Ω, ∃ c : Eˣ, ∀ v, τ.act (Subgroup.inclusion full t) v =
        (c : E) • (A i).projective.act (e.symm t) v) ∧
      ∀ g, ∃ c : Eˣ, ∀ v,
        τ.act ((z.localPerm i e h7).rangeRestrict g) v = (c : E) • S.fixedLift i g v := by
  obtain ⟨A⟩ := S.actions_nonempty he
  let l := Function.surjInv (z.localPerm i e h7).rangeRestrict_surjective
  have hl : Function.RightInverse l (z.localPerm i e h7).rangeRestrict :=
    Function.rightInverse_surjInv _
  let D := S.extension i A e h7 l hl
  exact ⟨A, D.full, D.τ, D.agrees, S.extension_factor i A e h7 l hl⟩

theorem retained :
    ∃ τ : Normalized E (z.localAut i).range (FourthPower.Space E (S.V i)),
      ∀ g, ∃ c : Eˣ, ∀ v, τ.act ((z.localAut i).rangeRestrict g) v =
        (c : E) • fourth E (S.fixedLift i g) v := by
  classical
  let l := Function.surjInv (z.localAut i).rangeRestrict_surjective
  have hl : Function.RightInverse l (z.localAut i).rangeRestrict :=
    Function.rightInverse_surjInv _
  exact ⟨S.plain i l hl, S.plain_factor i l hl⟩

theorem perfect {T H V : Type} [Group T] [Group H] [Group.IsPerfect T]
    [AddCommGroup V] [Module E V] (τ : ProjectiveRight E T V)
    (σ : ProjectiveRight E H V) (α : H →* MulAut T)
    (hf : Submodule.span E (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (hn : ∀ g t, ∃ c : Eˣ, (σ.act g).conj (τ.act t).toLinearMap =
      (c : E) • (τ.act (α g⁻¹ t)).toLinearMap) :
    (∀ g, α g = 1 → ∃ c : Eˣ, ∀ x, σ.act g x = (c : E) • x) ∧
    ∀ U : Submodule E V, (∀ t, ∀ v ∈ U, τ.act t v ∈ U) → U = ⊥ ∨ U = ⊤ :=
  ⟨Normalized.perfect_kernel τ σ α hf hn, Normalized.simple_of_span τ hf⟩

#print axioms Selection.Presentation.fixedLift_matrix
#print axioms Selection.Presentation.fixed_kernel
#print axioms Selection.Presentation.fixed_inner
#print axioms Selection.Presentation.imageAction
#print axioms Selection.Presentation.image_stationary
#print axioms Selection.Presentation.extension
#print axioms Selection.Presentation.extension_factor
#print axioms Selection.Presentation.plain_factor
#print axioms Normalized.perfect_kernel
#print axioms alternating
#print axioms retained
#print axioms perfect

end GI.Verify.SlotProjection
