import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitUniform

/-!
# Matrix coordinates fixed before the working field is chosen

Test the extended endomorphism on an arbitrary pure tensor, simultaneously
for all native matrices, vectors and extension coefficients.
-/

namespace GI.Verification.SlotUniformAudit

open GI.Vector.Affine GI.Vector.Affine.Frame Module TensorProduct

theorem tensor_agreement {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (s : N.SelectedSlot) (hs : N.action.Simple) :
    let K := N.powerBase.K
    ∃ (n : ℕ) (f : Matrix (Fin n) (Fin n) K →ₐ[K] End K N.V),
      2 ≤ n ∧ n ^ 2 = N.action.slotDegree s.U ∧ Function.Injective f ∧
      ∀ (E : Type) [Field E] [Algebra K E],
        ∃ g : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] N.V),
          Function.Injective g ∧
          g.range = Algebra.adjoin E (Set.range fun u : s.U =>
            (FourthPower.change E N.powerBase.representation).act u.val) ∧
          ∀ (m : Matrix (Fin n) (Fin n) K) (c : E) (v : N.V),
            g (Matrix.toLinAlgEquiv' (m.map (algebraMap K E))) (c ⊗ₜ[K] v) = c ⊗ₜ[K] f m v := by
  obtain ⟨n,f,hn,hd,hi,_,h⟩ :=
    s.uniform_split (N.commutant_field hs (N.dimension_pos_iff.mpr s.nontrivial))
  refine ⟨n,f,hn,hd,hi,?_⟩
  intro E _ _
  obtain ⟨g,⟨hg,hr,hm⟩,_⟩ := h E
  refine ⟨g,hg,hr,?_⟩
  intro m c v
  rw [hm,LinearMap.baseChange_tmul]

#print axioms SlotMatrix.extend_unique
#print axioms SelectedSlot.uniform_split
#print axioms tensor_agreement

end GI.Verification.SlotUniformAudit
