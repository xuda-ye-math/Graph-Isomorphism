import GITheory.LogSquared.Classical.PolarReadout

/-!
# Number of ambient projectors in the orthogonal scan

This counts the slots even if the scan terminates early. Constructing
the schedule and evaluating a projector have separate costs.
-/

namespace GI.LogSquared.Classical.Polar
open GI.Orthogonal GI.FiniteAlgebra Module

variable {F W : Type} [Field F] [Finite F] [AddCommGroup W] [Module F W] [Finite W]
    {Q : QuadraticForm F W} [DecidableEq F]

theorem pair_count (r : List (F × F)) (hu : r.Nodup)
    (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0) :
    r.length = (Nat.card F)^2 - 1 := by
  let _ := Fintype.ofFinite F
  have he : r.toFinset = Finset.univ.erase 0 := by
    ext x
    simp only [List.mem_toFinset,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨hn x,hall x⟩
  rw [← List.toFinset_card_of_nodup hu,he,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_prod,Nat.card_eq_fintype_card,pow_two]

private theorem flat_count {A : Type*} (rows : List (List A)) (k : ℕ)
    (h : ∀ row ∈ rows, row.length = k) :
    rows.flatten.length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatten_cons,List.length_append,h r (by simp),ih (fun t ht => h t (by simp [ht])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem projector_count (S : Schedule F Q) (l : Dual (ZMod p) F) (r : List (F × F))
    (ρ : ProjectiveRight K (omegaGroup Q) M) (hu : r.Nodup)
    (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0) :
    8 * (S.rows l r ρ).flatten.length ≤ finrank F W * ((Nat.card F)^2 - 1) := by
  obtain ⟨h,t⟩ := S.shape l r ρ
  rw [flat_count _ _ t,← Nat.mul_assoc,pair_count r hu hall hn]
  exact Nat.mul_le_mul_right _ h

end GI.LogSquared.Classical.Polar

