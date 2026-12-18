import GITheory.Group.Height.Outer.Geck.Positive.Reversal

/-!
# Independent checks of folded Weyl generation and root transport

The generated subgroup is expanded using the ordered products of the
simple-orbit reflections. The input is an arbitrary diagram automorphism
for a Cartan matrix of the stated type.
-/

namespace GI.Verify.GeckFolded

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι]

theorem period (D : Diagram b) (i : ι) :
    0 < (orbit D i).card ∧ ∀ n : ℕ, (D.root ^ n) i = i ↔ (orbit D i).card ∣ n :=
  ⟨orbit_card_pos D i, orbit_pow_eq_iff D i⟩

theorem expanded (D : Diagram b) :
    folded D = Subgroup.closure (Set.range (fun k : b.support =>
      ((List.range (orbit D k).card).map
        (fun n => weylGroup.ofIdx P ((D.root ^ n) k))).prod)) := by
  unfold folded
  simp_rw [orbitReflection_eq_range]

variable [P.IsReduced]

theorem fixed (h : TwistedType b e) (D : Diagram b) (w : P.weylGroup) :
    w ∈ Subgroup.closure (Set.range (fun k : b.support =>
      ((List.range (orbit D k).card).map
        (fun n => weylGroup.ofIdx P ((D.root ^ n) k))).prod)) ↔
      ∀ i, P.weylGroupToPerm w (D.root i) = D.root (P.weylGroupToPerm w i) := by
  rw [← expanded D, mem_folded_iff h]

theorem reach (h : TwistedType b e) (D : Diagram b) (j : ι) :
    ∃ (i : b.support) (w : P.weylGroup),
      w ∈ Subgroup.closure (Set.range (fun k : b.support =>
        ((List.range (orbit D k).card).map
          (fun n => weylGroup.ofIdx P ((D.root ^ n) k))).prod)) ∧
        P.weylGroupToPerm w i = j := by
  rw [← expanded D]
  exact exists_folded_preimage h D j

theorem reversal (h : TwistedType b e) (D : Diagram b) :
    ∃ w : P.weylGroup, (∀ i, P.weylGroupToPerm w (D.root i) = D.root (P.weylGroupToPerm w i)) ∧
      ∀ i, 0 < b.height (P.weylGroupToPerm w i) ↔ ¬0 < b.height i := by
  obtain ⟨w, hw, hs⟩ := folded_longest h D
  exact ⟨w, folded_commutes h D hw, hs⟩

theorem separation (h : TwistedType b e) (D : Diagram b) {i j : ι}
    (hne : ∀ n : ℕ, (D.root ^ n) j ≠ i) :
    ∃ w : P.weylGroup, (∀ k, P.weylGroupToPerm w (D.root k) = D.root (P.weylGroupToPerm w k)) ∧
      0 < b.height (P.weylGroupToPerm w i) ∧ ¬0 < b.height (P.weylGroupToPerm w j) := by
  have hne' : orb D i ≠ orb D j := by
    rw [Ne, orb_eq_iff, mem_orbit_iff]
    exact not_exists.mpr hne
  obtain ⟨w, hw, hp⟩ := separate_orbits h D hne'
  exact ⟨w, folded_commutes h D hw, hp⟩

#print axioms period
#print axioms expanded
#print axioms fixed
#print axioms reach
#print axioms reversal
#print axioms separation
#print axioms orbit_commute
#print axioms orbitReflection_inv
#print axioms orbitReflection_height
#print axioms orbitReflection_isPos
#print axioms positive_orbit
#print axioms inversions_orbit_lt
#print axioms orb_card_le
#print axioms Orb.pairing_zero

end GI.Verify.GeckFolded
