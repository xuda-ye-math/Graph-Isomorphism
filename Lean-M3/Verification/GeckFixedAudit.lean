import GITheory.Group.Height.Outer.Geck.Weyl.FixedCells

/-!
# Checks of the fixed Bruhat decomposition

Test the decomposition by recovering the full fixed matrix subgroup
as the join of its positive and monomial parts. Check uniqueness of
the normalized factors in the fixed subgroup.
-/

namespace GI.Verify.GeckFixed

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

theorem fixed_generated :
    ((splitDatum b K).U ⊓ fixedGroup D τ) ⊔ (monomial b K ⊓ fixedGroup D τ) =
      fixedGroup D τ := by
  refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
  intro g hg
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := fixed_cells_of_twist D τ g hg
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hn))
    (Subgroup.mem_sup_left hv)

theorem fixed_unique (u v u' v' : ↥((splitDatum b K).U ⊓ fixedGroup D τ))
    (n n' : ↥(monomial b K ⊓ fixedGroup D τ))
    (hn : n.val⁻¹ * u.val * n.val ∈ (splitDatum b K).opposite)
    (hn' : n'.val⁻¹ * u'.val * n'.val ∈ (splitDatum b K).opposite)
    (he : u.val * n.val * v.val = u'.val * n'.val * v'.val) :
    u = u' ∧ n = n' ∧ v = v' := by
  obtain ⟨hu,hm,hv⟩ := cell_unique u.property.1 v.property.1 u'.property.1 v'.property.1
    ⟨n.val,n.property.1⟩ ⟨n'.val,n'.property.1⟩ hn hn' he
  exact ⟨Subtype.ext hu,Subtype.ext (congrArg (fun x : monomial b K => x.val) hm),Subtype.ext hv⟩

#print axioms fixed_generated
#print axioms fixed_join
#print axioms fixed_monomial_unique
#print axioms fixed_cells_of_twist
#print axioms fixed_unique
#print axioms twist_upper
#print axioms twist_lower
#print axioms fixed_factors
#print axioms fixed_cell_normalized
#print axioms fixed_cells

end GI.Verify.GeckFixed
