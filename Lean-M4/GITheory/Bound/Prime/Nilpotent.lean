import GITheory.Bound.Prime.Series

/-!
# Supersolvability of finite nilpotent groups

A minimal normal subgroup of a nilpotent group meets its center, so
it contains a central subgroup of prime order. Minimality forces this
subgroup to be the entire layer.
-/

namespace GI.Faithful.Supersolvable

open Subgroup ChiefStep

variable {G : Type} [Group G] [Finite G]

theorem central_prime [Group.IsNilpotent G] {U : Subgroup G} [U.Normal]
    (h : MinimalNormal U) : (Nat.card U).Prime := by
  let V := U ⊓ center G
  have hn : V ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal h.nontrivial
  have := V.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := V)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hle := zpowers_le_of_mem x.property
  have he : Nat.card (zpowers x.val) = p := by rw [Nat.card_zpowers,orderOf_coe,hx]
  have hc : (zpowers x.val).Normal := normal_of_le_center (hle.trans inf_le_right)
  have hm := (h.minimal _ hc (hle.trans inf_le_left)).resolve_left (fun hb =>
    hp.ne_one (he.symm.trans ((eq_bot_iff_card _).mp hb)))
  rwa [← hm,he]

theorem of_nilpotent (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    Supersolvable G := by
  intro B U _ _ h
  let _ := section_normal (B := B) (U := U)
  exact central_prime h.section_minimal

theorem of_abelian (G : Type) [Group G] [Finite G] [IsMulCommutative G] :
    Supersolvable G := by
  let _ : CommGroup G :=
    { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp inferInstance }
  exact of_nilpotent _

end GI.Faithful.Supersolvable
