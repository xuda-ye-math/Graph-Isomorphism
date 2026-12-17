import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Split

/-!
# The size of one selected slot

Any choice of one representative per simple quotient element spans
the full algebra on the slot. The same representatives work over
every field extension, and their number bounds the square of the
natural module dimension.
-/

namespace GI.Vector.Affine.Frame.SelectedSlot

open Module TensorProduct GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (s : SelectedSlot N) (he : IsField (N.action.intertwiners ⊤))
    (E : Type) [Field E] [Algebra N.powerBase.K E]

include he

theorem same_class_iff (u v : s.U) :
    s.π u = s.π v ↔ ∃ c : Eˣ,
      (FourthPower.change E N.powerBase.representation).act u.val =
        (c : E) • (FourthPower.change E N.powerBase.representation).act v.val := by
  let ρ := FourthPower.change E N.powerBase.representation
  rw [eq_comm,← inv_mul_eq_one,← map_inv,← map_mul,s.change_scalar_iff he E]
  apply exists_congr
  intro c
  change ρ.act (v.val⁻¹ * u.val) = algebraMap E _ c.val ↔ ρ.act u.val = c.val • ρ.act v.val
  rw [ρ.act_mul_op]
  have hinv : ρ.act v.val⁻¹ * ρ.act v.val = 1 := by
    rw [← ρ.act_mul_op,mul_inv_cancel,ρ.act_one_op]
  have hrev : ρ.act v.val * ρ.act v.val⁻¹ = 1 := by
    rw [← ρ.act_mul_op,inv_mul_cancel,ρ.act_one_op]
  constructor
  · intro h
    rw [Algebra.smul_def,← h,mul_assoc,hinv,mul_one]
  · intro h
    rw [h,Algebra.smul_def,mul_assoc,hrev,mul_one]

variable (r : s.T → s.U) (hr : Function.RightInverse r s.π)

include hr in
theorem representative_span :
    (Algebra.adjoin E (Set.range fun u : s.U =>
      (FourthPower.change E N.powerBase.representation).act u.val)).toSubmodule =
    Submodule.span E (Set.range fun t : s.T =>
      (FourthPower.change E N.powerBase.representation).act (r t).val) := by
  let ρ := FourthPower.change E N.powerBase.representation
  let U : Submonoid (End E (E ⊗[N.powerBase.K] N.V)) := {
    carrier := Set.range fun u : s.U => ρ.act u.val
    one_mem' := ⟨1,ρ.act_one_op⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨v*u,ρ.act_mul_op v.val u.val⟩ }
  let x := fun t : s.T => ρ.act (r t).val
  change (Algebra.adjoin E (U : Set _)).toSubmodule = Submodule.span E (Set.range x)
  rw [Algebra.adjoin_eq_span, U.closure_eq]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    obtain ⟨c,hc⟩ := (s.same_class_iff he E u (r (s.π u))).mp (hr _).symm
    change ρ.act u.val = c.val • x (s.π u) at hc
    change ρ.act u.val ∈ Submodule.span E (Set.range x)
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨r t,rfl⟩

include hr in
theorem representative_rank :
    finrank E (Submodule.span E (Set.range fun t : s.T =>
      (FourthPower.change E N.powerBase.representation).act (r t).val)) =
      N.action.slotDegree s.U := by
  obtain ⟨n,f,_,hn,hi,hf⟩ := s.split he E
  rw [← s.representative_span he E r hr,← hf,← hn]
  change finrank E (LinearMap.range f.toLinearMap) = n ^ 2
  rw [LinearMap.finrank_range_of_inj (f := f.toLinearMap) hi,
    finrank_linearMap,finrank_pi,Fintype.card_fin,sq]

theorem degree_le_card : N.action.slotDegree s.U ≤ Nat.card s.T := by
  let _ := Fintype.ofFinite s.T
  obtain ⟨r,hr⟩ := s.onto.hasRightInverse
  rw [← s.representative_rank he N.powerBase.K r hr,Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

end GI.Vector.Affine.Frame.SelectedSlot
