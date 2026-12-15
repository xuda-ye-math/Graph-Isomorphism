import GITheory.Group.Simple.LineTests

/-!
# The minimum degree for failure of a short test

Any set whose pointwise stabilizer still maps onto the given simple
group leaves at least five letters outside it. At the proposed test
length this already excludes degrees through eight. Together with the
line argument, a doubly transitive counterexample must move every
letter outside any chosen pair under the canonical lift for that pair.
-/

namespace GI.RightAction

variable {G X T : Type*} [Group G] [Group T] [Finite G] [Fintype X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    {k : ℕ} (h : ρ.Covers p (k+1)) (hf : Function.Injective ρ.toPerm)

namespace Covers

include h hf

theorem remaining {s : Finset X} (hs : s.card ≤ k+1) : s.card + 5 ≤ Fintype.card X := by
  classical
  by_contra! ht
  apply h.forced_proper hs hf
  apply Finset.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ s
  · exact ρ.self_forced s hx
  apply ρ.mem_forced.mpr
  intro L _ hL
  apply ρ.perfect_small L sᶜ (by rw [Finset.card_compl]; omega) _ x (Finset.mem_compl.mpr hx)
  intro a ha g hg
  apply Finset.mem_compl.mpr
  intro hy
  have he := (ρ.actEquiv g).injective (show ρ.actEquiv g (ρ.act a g) = ρ.actEquiv g a from
    (ρ.mem_atPoints _ _).mp (hL hg) _ hy)
  exact Finset.mem_compl.mp ha (he ▸ hy)

theorem degree : k + 6 ≤ Fintype.card X := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset X)) (n := min (k+1) (Fintype.card X))
    (by rw [Finset.card_univ]; exact min_le_right _ _)
  have := h.remaining hf (s := s) (by omega)
  omega

theorem log_degree (hk : k = Nat.log 2 (Nat.card X)) : 3 ≤ k ∧ 9 ≤ Fintype.card X := by
  rw [Nat.card_eq_fintype_card] at hk
  have hd := h.degree hf
  have h2 : 2 ≤ k := hk.symm ▸ Nat.le_log_of_pow_le (by decide) (by omega)
  have h3 : 3 ≤ k := hk.symm ▸ Nat.le_log_of_pow_le (by decide) (by omega)
  exact ⟨h3,by omega⟩

end Covers

include hf

theorem no_short_cover (hp : Function.Surjective p) (hnt : ¬ ρ.ShortTest p) :
    ρ.Covers p (Nat.log 2 (Nat.card X)+1) ∧ 9 ≤ Fintype.card X := by
  have hc := ρ.covers_of_no_test p hp hnt
  rw [Nat.add_comm] at hc
  exact ⟨hc,(hc.log_degree hf rfl).2⟩

theorem short_of_small (hp : Function.Surjective p) (hn : Fintype.card X ≤ 8) :
    ρ.ShortTest p := by
  by_contra hnt
  have := (no_short_cover hf hp hnt).2
  omega

theorem no_short_line [DecidableEq X] (hp : Function.Surjective p) (hnt : ¬ ρ.ShortTest p)
    (hd : ρ.Double) {a b : X} (hab : a ≠ b) : ρ.line p a b = {a,b} := by
  have h := (no_short_cover hf hp hnt).1
  exact h.trivial_line hd hf (h.log_degree hf rfl).1 hab
    (by rw [Nat.card_eq_fintype_card]; exact Nat.lt_pow_succ_log_self (by decide) _)

end GI.RightAction
