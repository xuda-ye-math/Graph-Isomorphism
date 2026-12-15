import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Datum
import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Transport

/-!
# Checks for the folded torus

Double counting the pairings over two whole orbits gives a sharper
upper bound on the principal minor. The second check passes from
absolute root characters to the subgroup separation condition with
possibly different coefficient fields.
-/

namespace GI.Verification.GeckFoldSeparation

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ}

section Orbit

variable [Finite ι]

theorem row (D : Diagram b) {i k : ι} (hk : k ∈ orbit D i) (j : ι) :
    fold D k j = fold D i j := by
  obtain ⟨n,rfl⟩ := (mem_orbit_iff D i k).mp hk
  symm
  unfold fold
  apply Finset.sum_bij (fun l _ => (D.root ^ n) l)
  · exact fun l hl => (orbit_mem_pow D j l n).mpr hl
  · exact fun _ _ _ _ he => (D.root ^ n).injective he
  · intro l hl
    obtain ⟨x,rfl⟩ := (D.root ^ n).surjective l
    exact ⟨x,(orbit_mem_pow D j x n).mp hl,rfl⟩
  · intro l _
    rw [← diagramPower_root,(diagramPower D n).pairing]

theorem count (D : Diagram b) (i j : ι) :
    ((orbit D i).card : ℤ) * fold D i j =
      ∑ k ∈ orbit D i, ∑ l ∈ orbit D j, P.pairing k l := by
  calc
    _ = ∑ _ ∈ orbit D i, fold D i j := by simp
    _ = _ := Finset.sum_congr rfl (fun _ hk => (row D hk j).symm)

variable [P.IsReduced]

theorem balance (h : TwistedType b e) (D : Diagram b) (i j : ι) :
    ((orbit D i).card : ℤ) * fold D i j = ((orbit D j).card : ℤ) * fold D j i := by
  rw [count,count,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => laced_symmetric h.vertex.1 _ _

theorem minor_le_four (h : TwistedType b e) (D : Diagram b) (i j : ι) :
    fold D i i * fold D j j - fold D i j * fold D j i ≤ 4 := by
  have hn : 0 ≤ fold D i j * fold D j i := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < ((orbit D i).card : ℤ) by
      exact_mod_cast orbit_card_pos D i)
    rw [← mul_assoc,balance h D i j,mul_assoc,← sq]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  rw [fold_self h,fold_self h]
  omega

end Orbit

section Characters

variable [Fintype ι] [P.IsReduced] {K : Type*} [Field K] [Finite K]

theorem realize (h : TwistedType b e) (D : Diagram b) (τ : RingAut K) (c : Coloring b)
    {L : Orb D → Subfield K}
    (w : RootWeights (fixedH D τ) (fixedBlock D τ) (fun O => ↥(L O)))
    (hw : ∀ O d, ((w.χ O d).val : K) =
      (rootCharacter b K O.rep ⟨d.val,d.property.1⟩).val)
    (t : Kˣ) (ht : τ t.val = t.val) (ho : 7 < orderOf t) :
    (foldedDatum D τ).Separation w := by
  refine fold_separated h D (B := foldedDatum D τ) (L := L) w t ho
    (fun _ => Iff.rfl) (fun i => ?_)
  obtain ⟨d,hd,hχ⟩ := fold_transfer h D τ c t ht i
  refine ⟨d,hd,fun O => ?_⟩
  exact (hw O d).trans ((congrArg Units.val (hχ O.rep)).trans
    (Units.val_zpow_eq_zpow_val t _))

end Characters

end GI.Verification.GeckFoldSeparation

#print axioms GI.Geck.Bruhat.fold
#print axioms GI.Geck.Bruhat.fold_orbit
#print axioms GI.Geck.Bruhat.fold_period
#print axioms GI.Geck.Bruhat.fold_self
#print axioms GI.Geck.Bruhat.fold_entry_bounds
#print axioms GI.Geck.Bruhat.fold_bounds
#print axioms GI.Geck.Bruhat.pairingSum
#print axioms GI.Geck.Bruhat.pairingSum_eq_fold
#print axioms GI.Geck.Bruhat.fold_period_exists
#print axioms GI.Geck.Bruhat.pairingSum_lower
#print axioms GI.Geck.Bruhat.pairingSum_symmetric
#print axioms GI.Geck.Bruhat.pairingSum_reflect
#print axioms GI.Geck.Bruhat.fold_full_bounds
#print axioms GI.Geck.Bruhat.fold_minor_bounds
#print axioms GI.Geck.Bruhat.fold_separation_powers
#print axioms GI.Geck.Bruhat.fold_separation_of_order
#print axioms GI.Geck.Bruhat.fold_separated
#print axioms GI.Geck.Bruhat.fold_weyl
#print axioms GI.Geck.Bruhat.fold_weyl_inv
#print axioms GI.Geck.Bruhat.fold_pull
#print axioms GI.Geck.Bruhat.fold_transfer
#print axioms GI.Verification.GeckFoldSeparation.row
#print axioms GI.Verification.GeckFoldSeparation.count
#print axioms GI.Verification.GeckFoldSeparation.balance
#print axioms GI.Verification.GeckFoldSeparation.minor_le_four
#print axioms GI.Verification.GeckFoldSeparation.realize
