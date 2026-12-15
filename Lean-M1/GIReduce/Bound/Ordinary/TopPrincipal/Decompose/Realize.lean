import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Lifts
import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Presentation
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitFamily

/-!
# The selected matrix factors over a common working field

Conjugation acts on the extended subgroup generators by the inverse
index action. Consequently the lifted local changes of coordinates
are available on the whole selection at once.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

open Module GI.FiniteAlgebra GI.Vector.Coordinates
open scoped TensorProduct

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    (z : Selection B) (E : Type) [Field E] [Algebra N.powerBase.K E]

private theorem normalize {n : z.family.I → ℕ}
    (f : ∀ i, End E (Fin (n i) → E) →ₐ[E] End E (E ⊗[N.powerBase.K] N.V))
    (hr : ∀ i, (f i).range = Algebra.adjoin E (Set.range fun u : z.family.U i =>
      (FourthPower.change E N.powerBase.representation).act u.val))
    (g : N.G) (i : z.family.I) :
    (f (z.π g i)).range.map (LinearEquiv.conjAlgEquiv E
      ((FourthPower.change E N.powerBase.representation).equiv g)).toAlgHom = (f i).range := by
  let ρ := FourthPower.change E N.powerBase.representation
  rw [hr,hr,AlgHom.map_adjoin]
  congr 1
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨⟨g⁻¹ * u.val * g,(z.mem_π g i _).mp u.property⟩,(ρ.onEnd_act g u.val).symm⟩
  · rintro ⟨u,rfl⟩
    have hg : g⁻¹ * (g * u.val * g⁻¹) * g = u.val := by
      rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
    let v : z.family.U (z.π g i) :=
      ⟨g * u.val * g⁻¹,(z.mem_π g i _).mpr (hg.symm ▸ u.property)⟩
    exact ⟨ρ.act v.val,⟨v,rfl⟩,(ρ.onEnd_act g v.val).trans (congrArg ρ.act hg)⟩

theorem presentation_nonempty (he : IsField (N.action.intertwiners ⊤)) :
    Nonempty (z.Presentation E) := by
  choose n f hn hd hi hr using fun i => (z.family.slot i).split he E
  obtain ⟨L,h1,hm,hL⟩ := Decompose.lifts (FourthPower.change E N.powerBase.representation)
    z.π f hi (normalize z E f hr)
  exact ⟨⟨n,f,hn,hd,hi,hr,L,h1,hm,hL⟩⟩

namespace Presentation

variable {z E} (S : z.Presentation E)

theorem commute (i j : z.family.I) (h : i ≠ j) (a : End E (S.V i)) (b : End E (S.V j)) :
    Commute (S.f i a) (S.f j b) := by
  apply z.family.change_commute z.commute E i j h
  · rw [← S.hr i]
    exact ⟨a,rfl⟩
  · rw [← S.hr j]
    exact ⟨b,rfl⟩

end Presentation
end GI.Vector.Affine.Frame.Selection
