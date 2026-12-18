import GITheory.Group.Simple.PerfectFixed

/-!
# A logarithmic point test from a nontrivial two-point line

Small lines give doubling at each step using all perfect subgroups.
For a large line the canonical lifts give faster growth, so two fewer
steps are enough. The conclusion preserves the original binary
logarithm and its additive constant.
-/

namespace GI.RightAction.Covers

variable {G X T : Type*} [Group G] [Group T] [Finite G] [Fintype X] [DecidableEq X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    {k : ℕ} (h : ρ.Covers p (k+1)) (hd : ρ.Double) (hf : Function.Injective ρ.toPerm)
    (hk : 3 ≤ k)

include h hd hk

theorem closed_line {a b : X} (hab : a ≠ b) : ρ.LineClosed p (ρ.line p a b) := by
  have he (x : X) (hx : x ∈ ρ.line p a b) : ∃ y, x ≠ y ∧ ρ.line p x y = ρ.line p a b := by
    by_cases hxa : a = x
    · subst x; exact ⟨b,hab,rfl⟩
    · exact ⟨a,Ne.symm hxa,(ρ.line_swap p x a).trans (h.exchange hd hk hab hxa hx)⟩
  intro x hx z hz hxz
  obtain ⟨y,hxy,heq⟩ := he x hx
  rw [← heq] at hz ⊢
  exact (h.exchange hd hk hxy hxz hz).le

include hf

theorem forced_growth (hlo : ∀ a b, a ≠ b → 3 ≤ (ρ.line p a b).card)
    (hhi : ∀ a b, a ≠ b → (ρ.line p a b).card ≤ 6)
    (m : ℕ) (hm : m ≤ k+1) : ∃ s : Finset X, s.card ≤ m ∧ 2^m ≤ (ρ.forced s).card+1 := by
  induction m with
  | zero => exact ⟨∅,le_rfl,Nat.le_add_left _ _⟩
  | succ m ih =>
    obtain ⟨s,hs,hsize⟩ := ih (by omega)
    obtain ⟨x,_,hx⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_univ_iff.mpr (h.forced_proper (by omega : s.card ≤ k+1) hf))
    let t := insert x s
    have hxt : x ∈ ρ.forced t := ρ.self_forced t (Finset.mem_insert_self _ _)
    have hc := h.forced_closed (by omega) hhi
    have he := h.grow hd hk (m := 2) hlo (hc s) hx hxt
      (fun a ha => hc t x hxt a (ρ.forced_mono (Finset.subset_insert _ _) ha)
        (fun heq => hx (heq.symm ▸ ha)))
    exact ⟨t,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),by rw [pow_succ]; omega⟩

theorem fast_growth (hlo : ∀ a b, a ≠ b → 7 ≤ (ρ.line p a b).card)
    (m : ℕ) (hm : m+1 ≤ k) :
    ∃ s : Finset X, s.card ≤ m ∧ 6^m ≤ 5 * (ρ.selected p s).card+1 := by
  induction m with
  | zero => exact ⟨∅,le_rfl,Nat.le_add_left _ _⟩
  | succ m ih =>
    obtain ⟨s,hs,hsize⟩ := ih (by omega)
    obtain ⟨x,_,hx⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_univ_iff.mpr (h.selected_proper (by omega : s.card ≤ k+1) hf))
    have ht := (Finset.card_insert_le x s).trans (Nat.succ_le_succ hs)
    have hxt : x ∈ ρ.selected p (insert x s) :=
      h.self_selected (by omega) (Finset.mem_insert_self _ _)
    have he := h.grow hd hk (m := 6) hlo (h.selected_line (by omega)) hx hxt
      (h.selected_join (by omega) x)
    exact ⟨_,ht,by rw [pow_succ]; omega⟩

omit h hd hf hk in
private theorem numeric {m : ℕ} (hm : 3 ≤ m) : 5 * 2^(m+2) ≤ 6^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [show m+1+2=m+2+1 by omega,pow_succ 2,pow_succ 6,← mul_assoc]
    omega

theorem no_large_line {a b : X} (hab : a ≠ b) (hn : Fintype.card X < 2^(k+1))
    (hlo : ∀ x y, x ≠ y → 7 ≤ (ρ.line p x y).card) : False := by
  have hs : ({a,b} : Finset X).card ≤ k+1 := by rw [Finset.card_pair hab]; omega
  obtain ⟨x,_,hx⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.mpr (h.selected_proper hs hf))
  have hbig := h.grow hd hk (m := 6) hlo (h.closed_line hd hk hab) hx
    (Finset.mem_univ x) (fun _ _ => Finset.subset_univ _)
  rw [Finset.card_univ] at hbig
  have hw := hlo a b hab
  have hk' : 4 ≤ k := by
    by_contra! hk'
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ 4 by omega)
    omega
  obtain ⟨s,hcard,hsize⟩ := h.fast_growth hd hf hk hlo (k-1) (by omega)
  have hlt := Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr (h.selected_proper (by omega : s.card ≤ k+1) hf))
  rw [Finset.card_univ] at hlt
  have hnum := numeric (show 3 ≤ k-1 by omega)
  rw [show k-1+2=k+1 by omega] at hnum
  omega

theorem trivial_line {a b : X} (hab : a ≠ b) (hn : Fintype.card X < 2^(k+1)) :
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
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (h.forced_proper hcard hf))
    rw [Finset.card_univ] at hlt
    omega
  · apply h.no_large_line hd hf hk hab hn
    intro x y hxy
    rw [h.line_size hd (by omega) hxy hab]
    omega

end GI.RightAction.Covers
