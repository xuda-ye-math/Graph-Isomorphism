import GITheory.Group.Height.Large

/-!
# Solvable groups have short derived series

A self-centralizing normal central extension of a layer is metabelian
in a solvable group. Passing to the quotient removes two derived steps
at the cost of a definite drop in the square root of the additive
binary length.
-/

namespace GI.Height

universe u

open Subgroup

variable {G : Type u} [Group G]

theorem CentralLayer.metabelian (h : CentralLayer G) [Group.IsSolvable G] :
    Subgroup.derivedSeries G 2 = ⊥ := by
  obtain ⟨H,_,p,hp,hz,hl⟩ := h
  have := Group.isSolvable_of_surjective hp
  have he : (_root_.commutator G).map p = ⊥ := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hp,← commutator_def]
    exact (commutator_eq_bot_iff H).mpr hl.of_solvable
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_one,commutator_eq_bot_iff_le_centralizer]
  exact (((_root_.commutator G).map_eq_bot_iff.mp he).trans hz).trans
    (center_le_centralizer _)

theorem CentralLayer.derived {K : Subgroup G} [K.Normal] [Group.IsSolvable K]
    (h : CentralLayer K) {m : ℕ} (ht : Subgroup.derivedSeries (G ⧸ K) m = ⊥) :
    Subgroup.derivedSeries G (m+2) = ⊥ := by
  have hd := Subgroup.map_derivedSeries_le_derivedSeries (QuotientGroup.mk' K) m
  rw [ht,le_bot_iff,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at hd
  have he := congrArg (Subgroup.map K.subtype) h.metabelian
  rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator,Subgroup.derivedSeries_one,map_commutator_eq,
    range_subtype,Subgroup.map_bot] at he
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ]
  have hu := Subgroup.commutator_mono hd hd
  exact bot_unique ((Subgroup.commutator_mono hu hu).trans he.le)

private theorem square_step {n k m : ℕ} (hk : 0 < k) (h : n + k ≤ 5*k^2)
    (hm : m^2 ≤ 256*n) : (m+2)^2 ≤ 256*(n+k) := by
  have hb : m ≤ 40*k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    omega
  nlinarith

theorem solvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ m : ℕ, Subgroup.derivedSeries G m = ⊥ ∧ m^2 ≤ 256 * volume G := by
  rcases subsingleton_or_nontrivial G with _|_
  · exact ⟨0,Subsingleton.elim _ _,by simp⟩
  obtain ⟨K,h⟩ := Large.exists_large G
  have := h.normal
  have he : volume G = volume (G ⧸ K) + volume K := (volume.quotient K).trans (add_comm _ _)
  have hs := h.size
  have hp := h.positive
  obtain ⟨m,hm,hb⟩ := solvable (G ⧸ K)
  exact ⟨m+2,h.layer.derived hm,by rw [he]; exact square_step hp (he.ge.trans hs) hb⟩
termination_by volume G
decreasing_by omega

end GI.Height

