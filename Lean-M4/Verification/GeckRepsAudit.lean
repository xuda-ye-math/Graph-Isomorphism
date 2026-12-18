import GITheory.Group.Height.Outer.Geck.Diagram.Reps.Flip

/-!
# Fixed representatives and sign-reversing conjugation

The root-generated subgroup is written as the join of the fixed
root blocks. The transporter statement uses the action on absolute
roots, independently of the folded action.
-/

namespace GI.Verify.GeckReps

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
  {K : Type*} [Field K] [Finite K] {e : ℕ}
  (h : TwistedType b e) (D : Diagram b) (τ : RingAut K)

include h

theorem lift (w : P.weylGroup)
    (hw : ∀ i, P.weylGroupToPerm w (D.root i) = D.root (P.weylGroupToPerm w i)) :
    ∃ n : monomial b K, n.val ∈ fixedGroup D τ ∧
      n.val ∈ (⨆ O : Orb D, fixedBlock D τ O) ∧ weylHom b K n = w := by
  obtain ⟨n, hn, he⟩ := folded_rep h D τ w ((mem_folded_iff h D w).mpr hw)
  exact ⟨⟨n.val, n.property.1⟩, n.property.2, hn, he⟩

theorem representatives (n : Rep b K) (hn : n ∈ monomial b K) (hf : n ∈ fixedGroup D τ) :
    ∃ r ∈ (⨆ O : Orb D, fixedBlock D τ O),
      ∃ d ∈ GI.Geck.Bruhat.diagonal b K, d ∈ fixedGroup D τ ∧ n = r * d := by
  obtain ⟨r, hr, d, hd, he⟩ := folded_representatives h D τ n ⟨hn, hf⟩
  exact ⟨r, hr, d, hd.1, hd.2, he⟩

theorem transporter (j : ι) :
    ∃ (i : b.support) (n : monomial b K), n.val ∈ fixedGroup D τ ∧
      n.val ∈ (⨆ O : Orb D, fixedBlock D τ O) ∧ P.weylGroupToPerm (weylHom b K n) i = j := by
  obtain ⟨i, w, hw, he⟩ := exists_folded_preimage h D j
  obtain ⟨n, hf, hn, rfl⟩ := lift h D τ w (folded_commutes h D hw)
  exact ⟨i, n, hf, hn, he⟩

theorem opposite :
    ∃ g ∈ fixedGroup D τ, g ∈ (⨆ O : Orb D, fixedBlock D τ O) ∧
      conjSub g (foldedDatum D τ).U = (foldedDatum D τ).opposite := by
  obtain ⟨n, hn, _, he⟩ := folded_root_flip h D τ
  exact ⟨n.val, n.property.2, hn, he⟩

#print axioms lift
#print axioms representatives
#print axioms transporter
#print axioms opposite
#print axioms fixedWeyl_range
#print axioms fixedWeyl_eq_one
#print axioms orbitWeyl_roots
#print axioms folded_rep
#print axioms folded_representatives
#print axioms folded_root_flip
#print axioms folded_flip
#print axioms folded_opposite

end GI.Verify.GeckReps
