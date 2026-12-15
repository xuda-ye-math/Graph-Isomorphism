import GITheory.Group.Simple.Obstruction

/-!
# Few moving orbits after marking letters

Distinct moving orbits of a stabilizer lift are disjoint and large.
In a minimum counterexample an ordered pair leaves at most three such
orbits and has no fixed letter outside the pair. In particular there
are at most three orbits on ordered triples of distinct letters.
-/

namespace GI.RightAction.ShortTest.Obstruction

open scoped Classical

universe u w

variable {G X : Type u} {T : Type w} [Group G] [Group T] [Finite G] [Fintype X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    (h : Obstruction ρ p)

include h

theorem orbit_bound {s : Finset X} (hs : 0 < s.card)
    (hk : s.card ≤ Nat.log 2 (Nat.card X)+1) (u : Finset X)
    (hm : ∀ x ∈ u, x ∉ ρ.selected p s)
    (hd : ∀ x ∈ u, ∀ y ∈ u, ∀ g ∈ ρ.pointLift p s, ρ.act x g = y → x = y) :
    u.card * 2 ^ (Nat.log 2 (Nat.card X)+1-s.card) + s.card ≤ Nat.card X := by
  let r := ρ.orbitPartition (ρ.pointLift p s)
  let O := fun x => Finset.univ.filter (r x)
  have hor (x y) : y ∈ O x ↔ r x y := by simp [O]
  have hdisj : (u : Set X).PairwiseDisjoint O := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro x hx y hy ⟨z,hz⟩
    obtain ⟨hxz,hyz⟩ := Finset.mem_inter.mp hz
    obtain ⟨g,hg,hxy⟩ := r.iseqv.trans ((hor _ _).mp hxz) (r.iseqv.symm ((hor _ _).mp hyz))
    exact hd x hx y hy g hg hxy
  have hsub : u.biUnion O ⊆ sᶜ := by
    intro y hy
    apply Finset.mem_compl.mpr
    intro hys
    obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨g,hg,he⟩ := (hor _ _).mp hxy
    have hyf := h.covers.fixed_self hk (show y ∈ (s : Set X) from hys)
    have hxe : x = y := (ρ.actEquiv g).injective (he.trans (show ρ.act y g = y from hyf hg).symm)
    exact hm x hx (h.covers.self_selected hk (hxe.symm ▸ hys))
  have hsize (x) (hx : x ∈ u) :
      2 ^ (Nat.log 2 (Nat.card X)+1-s.card) ≤ (O x).card := by
    apply moving_size h.smaller h.failure hs (h.covers s hk) _
      ⟨x,(hor _ _).mpr (r.iseqv.refl x),hm x hx⟩
    intro z hz g hg
    exact (hor _ _).mpr (r.iseqv.trans ((hor _ _).mp hz) ⟨g,hg,rfl⟩)
  have hle := Finset.sum_le_sum hsize
  rw [Finset.sum_const,smul_eq_mul,← Finset.card_biUnion hdisj] at hle
  have hup := hle.trans (Finset.card_le_card hsub)
  rw [Finset.card_compl] at hup
  rw [Nat.card_eq_fintype_card] at *
  have := s.card_le_univ
  omega

theorem orbit_count {s : Finset X} (hs : 0 < s.card)
    (hk : s.card ≤ Nat.log 2 (Nat.card X)+1) (u : Finset X)
    (hm : ∀ x ∈ u, x ∉ ρ.selected p s)
    (hd : ∀ x ∈ u, ∀ y ∈ u, ∀ g ∈ ρ.pointLift p s, ρ.act x g = y → x = y) :
    u.card < 2 ^ s.card := by
  have hle := h.orbit_bound hs hk u hm hd
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card X)
  by_contra! ht
  have hmul := Nat.mul_le_mul_right (2 ^ (Nat.log 2 (Nat.card X)+1-s.card)) ht
  rw [← pow_add,Nat.add_sub_of_le hk] at hmul
  omega

theorem pair_count [DecidableEq X] {a b : X} (hab : a ≠ b) (u : Finset X)
    (hm : ∀ x ∈ u, x ≠ a ∧ x ≠ b)
    (hd : ∀ x ∈ u, ∀ y ∈ u, ∀ g ∈ ρ.pointLift p {a,b}, ρ.act x g = y → x = y) :
    u.card ≤ 3 := by
  have hcard := Finset.card_pair hab
  have hk := h.degree.1
  have hmove (x) (hx : x ∈ u) : x ∉ ρ.line p a b := by
    rw [h.line hab]
    simp [(hm x hx).1,(hm x hx).2]
  have := h.orbit_count (s := {a,b}) (by omega) (by omega) u hmove hd
  rw [hcard] at this
  omega

theorem triple_count {a b : X} (hab : a ≠ b) (u : Finset X)
    (hm : ∀ x ∈ u, x ≠ a ∧ x ≠ b)
    (hd : ∀ x ∈ u, ∀ y ∈ u, ∀ g, ρ.act a g = a → ρ.act b g = b → ρ.act x g = y → x = y) :
    u.card ≤ 3 := by
  apply h.pair_count hab u hm
  intro x hx y hy g hg
  have hk := h.degree.1
  have hlo := (Simple.coreLift.spec (h.covers {a,b}
    (by rw [Finset.card_pair hab]; omega))).1 hg
  have hfix := (ρ.mem_atPoints _ _).mp hlo
  exact hd x hx y hy g (hfix a (by simp)) (hfix b (by simp))

end GI.RightAction.ShortTest.Obstruction
