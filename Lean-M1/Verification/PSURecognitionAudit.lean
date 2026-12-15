import GITheory.Group.Height.Outer.PSU.Recognize.Root
import GITheory.Group.Height.Outer.PSU.Recognize.Generation

/-!
# Verification of unitary root recognition and generation

The first test states the Sylow-center characterization directly on
elements of the quotient. The second spells out the root conjugacy.
The final test spells out the star equation and uses simplicity of
the target and imposes no further condition on the size of the field.
-/

namespace GI.Verification.PSURecognitionAudit

open GI.Height.OuterBudget.Unitary

variable {ι F T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    {z δ : F} (q : SU ι F →* T)

theorem center_test [Finite F] (hz : star z ≠ z)
    (hk : ∀ g : SU ι F, q g = 1 → ∀ h : SU ι F, h*g = g*h) :
    ∃ S : Sylow (ringChar F) (SU ι F), ∀ t : T,
      (t ∈ S.map q ∧ ∀ u ∈ S.map q, u*t = t*u) ↔
        ∃ c h, q (shift 0 c h) = t := by
  have hker : q.ker ≤ Subgroup.center (SU ι F) :=
    fun g hg => Subgroup.mem_center_iff.mpr (hk g hg)
  obtain ⟨S,hh⟩ := (H_isPGroup (p := ringChar F) (ι := ι) (F := F)).exists_le_sylow
  refine ⟨S,fun t => ?_⟩
  change t ∈ Recognize.middle (S.map q) ↔ t ∈ root q
  rw [Recognize.root_middle hz q hker S.toSubgroup S.isPGroup hh]

theorem conjugacy [Finite F] (hz : star z ≠ z) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (a : MulAut T) :
    ∃ g : SU ι F, ∀ t : T,
      (∃ c h, a (q (shift 0 c h)) = t) ↔
        (∃ c h, q g * q (shift 0 c h) * (q g)⁻¹ = t) := by
  obtain ⟨g,hg⟩ := root_conjugate q hq hk hz a
  refine ⟨g,fun t => ?_⟩
  have he (b : MulAut T) :
      (∃ c h, b (q (shift 0 c h)) = t) ↔ t ∈ (root q).map b.toMonoidHom := by
    constructor
    · rintro ⟨c,h,rfl⟩
      exact ⟨_,⟨c,h,rfl⟩,rfl⟩
    rintro ⟨_,⟨c,h,rfl⟩,he⟩
    exact ⟨c,h,he⟩
  exact (he a).trans ((iff_of_eq (congrArg (fun S : Subgroup T => t ∈ S) hg)).trans
    (he (MulAut.conj (q g))).symm)

theorem generate [IsSimpleGroup T] (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (SU ι F))
    (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ) :
    Subgroup.closure {g : T | g = q (weyl ι δ hd hs) ∨
      ∃ (x : ι → F) (t : F) (h : t + star t = -∑ i, star (x i) * x i),
        q (shift x t h) = g} = ⊤ := by
  apply generates q hq hk hz hd hs
  · rintro _ ⟨x,t,h,rfl⟩
    exact Subgroup.subset_closure (Or.inr ⟨x,t,h,rfl⟩)
  exact Subgroup.subset_closure (Or.inl rfl)

#print axioms Recognize.conjugate_middle
#print axioms Recognize.fixed
#print axioms central_scalar
#print axioms central_fix
#print axioms Recognize.sylow_axis
#print axioms Recognize.centralizer
#print axioms Recognize.quotient_commute
#print axioms Recognize.root_middle
#print axioms root_conjugate
#print axioms Recognize.reachable
#print axioms root_core
#print axioms generates
#print axioms aut_ext
#print axioms center_test
#print axioms conjugacy
#print axioms generate

end GI.Verification.PSURecognitionAudit
