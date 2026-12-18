import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.CentralSimple
import GITheory.Vector.Affine.Principal.Product

/-!
# Checks of commuting matrix factors

The radical calculation works over any field. Over a finite field,
each factor is a full matrix algebra of positive degree, and its
dimension is the square of that degree. The product of all factor
dimensions on any finite subset is bounded by the ambient dimension.
-/

namespace GI.Verification.ChiefCentralSimpleAudit

open GI.Vector.Coordinates.ChiefSection Module

variable {F I X : Type} [Field F] [AddCommGroup X] [Module F X]
    [Module.Finite F X] [Nontrivial X] (A : I → Subalgebra F (End F X))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, Commute a b)
    (hf : (⨆ i, A i) = ⊤)

include hc hf

theorem radical (i : I) : Ring.jacobson (A i) = ⊥ := by
  have : IsArtinianRing (A i) := IsArtinianRing.of_finite F (A i)
  exact nilpotent_ideal_eq_bot A hc hf i _ IsSemiprimaryRing.isNilpotent

theorem degree [Finite F] (i : I) :
    ∃ n : ℕ, 0 < n ∧ n^2 = finrank F (A i) ∧
      Nonempty (End F (Fin n → F) ≃ₐ[F] A i) := by
  obtain ⟨n,⟨e⟩⟩ := matrix_factor A hc hf i
  have hd : n^2 = finrank F (A i) := by
    rw [← e.toLinearEquiv.finrank_eq,finrank_linearMap,finrank_pi,Fintype.card_fin,sq]
  refine ⟨n,?_,hd,⟨e⟩⟩
  exact Nat.pos_of_ne_zero fun h => (ne_of_gt (finrank_pos (R := F) (M := A i)))
    (by rw [← hd,h]; decide)

theorem subfamily (s : Finset I) :
    ∏ i ∈ s, finrank F (A i) ≤ finrank F X ^ 2 := by
  have : ∀ i, IsSimpleRing (A i) := factor_simple A hc hf
  have : ∀ i, Algebra.IsCentral F (A i) := factor_central A hc hf
  have hp := GI.Vector.Affine.Slots.product_bound (B := End F X) F (fun i => A i) s
    (fun i _ => (A i).val) (fun i _ j _ h x y => hc i j h _ x.property _ y.property)
  rwa [finrank_linearMap,← sq] at hp

#print axioms nilpotent_ideal_eq_bot
#print axioms factor_central
#print axioms factor_simple
#print axioms matrix_factor
#print axioms radical
#print axioms degree
#print axioms subfamily

end GI.Verification.ChiefCentralSimpleAudit
