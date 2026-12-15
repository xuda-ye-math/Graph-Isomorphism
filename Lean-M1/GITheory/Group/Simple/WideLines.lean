import GITheory.Group.Simple.Rays

/-!
# A line test with one fewer mark

A proper closed set can be extended once more inside the whole
domain. For small lines this yields a further doubling without
costing a mark. For large lines the only borderline value is handled
by counting the points outside the three-point fixed set.
-/

namespace GI.RightAction.Covers

variable {G X T : Type*} [Group G] [Group T] [Finite G] [Fintype X] [DecidableEq X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    {k : ℕ} (h : ρ.Covers p (k+1)) (hd : ρ.Double) (hf : Function.Injective ρ.toPerm)
    (hk : 3 ≤ k)

private theorem wide_numeric {m : ℕ} (hm : 4 ≤ m) : 5 * 2^(m+3) ≤ 6^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [show m+1+3=m+3+1 by omega,pow_succ 2,pow_succ 6,← mul_assoc]
    omega

include h hd hf hk

theorem large_wide {a b : X} (hab : a ≠ b) (hn : Fintype.card X + 1 < 2^(k+2))
    (hw : ∀ x y, x ≠ y → 7 ≤ (ρ.line p x y).card) : False := by
  by_cases hk' : 5 ≤ k
  · obtain ⟨s,hcard,hsize⟩ := h.fast_growth hd hf hk hw (k-1) (by omega)
    have hlt := (ρ.selected p s).card_le_univ
    have hnum := wide_numeric (show 4 ≤ k-1 by omega)
    rw [show k-1+3=k+2 by omega] at hnum
    omega
  let s := ({a,b} : Finset X)
  have hs : s.card = 2 := Finset.card_pair hab
  have hc := h.closed_line hd hk hab
  obtain ⟨x,_,hx⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.mpr (h.selected_proper (by omega : s.card ≤ k+1) hf))
  have hbig := h.grow hd hk (m := 6) hw hc hx
    (Finset.mem_univ x) (fun _ _ => Finset.subset_univ _)
  rw [Finset.card_univ] at hbig
  have hlo := hw a b hab
  have heq : k = 4 := by
    by_contra! hne
    have he : k = 3 := by omega
    rw [he] at hn
    omega
  rw [heq] at hn
  let t := insert x s
  have ht : t.card ≤ 3 := (Finset.card_insert_le x s).trans (by omega)
  have hxt : x ∈ ρ.selected p t :=
    h.self_selected (by omega) (Finset.mem_insert_self _ _)
  have hin := h.grow hd hk (m := 6) hw hc hx hxt (h.selected_join (s := s) (by omega) x)
  obtain ⟨z,_,hz⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.mpr (h.selected_proper (by omega : t.card ≤ k+1) hf))
  have hout := h.outside_square hd hk hab (by omega : t.card + 1 ≤ k)
    (by simp [t,s]) (by simp [t,s]) hz (m := 6) hw
  omega

theorem wide_line {a b : X} (hab : a ≠ b) (hn : Fintype.card X + 1 < 2^(k+2)) :
    ρ.line p a b = {a,b} := by
  have hpair := Finset.card_pair hab
  have hsub : ({a,b} : Finset X) ⊆ ρ.line p a b := h.self_selected (by omega)
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  by_contra! hlarge
  have hlo (x y : X) (hxy : x ≠ y) : 3 ≤ (ρ.line p x y).card := by
    rw [h.line_size hd (by omega) hxy hab]
    omega
  by_cases hs : (ρ.line p a b).card ≤ 6
  · have hhi (x y : X) (hxy : x ≠ y) : (ρ.line p x y).card ≤ 6 := by
      rw [h.line_size hd (by omega) hxy hab]; exact hs
    obtain ⟨s,hcard,hsize⟩ := h.forced_growth hd hf hk hlo hhi _ le_rfl
    obtain ⟨x,_,hx⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_univ_iff.mpr (h.forced_proper hcard hf))
    have hbig := h.grow hd hk (m := 2) hlo (h.forced_closed (by omega) hhi s) hx
      (Finset.mem_univ x) (fun _ _ => Finset.subset_univ _)
    rw [Finset.card_univ] at hbig
    rw [pow_succ] at hn
    omega
  · apply h.large_wide hd hf hk hab hn
    intro x y hxy
    rw [h.line_size hd (by omega) hxy hab]
    omega

end GI.RightAction.Covers
