import GITheory.Bound.Prime.Series

/-!
# Equivalence with a normal series of prime factors

The terms of the series are normal in the whole group. Projecting
through a quotient deletes the steps that collapse. A minimal normal
subgroup embeds in the first prime factor at which it appears.
-/

namespace GI.Faithful

open Subgroup ChiefStep

inductive PrimeSeries (G : Type) [Group G] : Subgroup G → Prop
  | bot : PrimeSeries G ⊥
  | step {B U : Subgroup G} [B.Normal] [U.Normal] (earlier : PrimeSeries G B)
      (strict : B < U) (prime : (Nat.card (sectionGroup B U)).Prime) : PrimeSeries G U

namespace PrimeSeries

variable {G H : Type} [Group G] [Group H] {B U V : Subgroup G}

theorem project_card (q : G →* H) [B.Normal] [(B.map q).Normal] :
    Nat.card (sectionGroup (B.map q) (U.map q)) ∣ Nat.card (sectionGroup B U) := by
  let f := QuotientGroup.map B (B.map q) q (B.le_comap_map q)
  have he : (sectionGroup B U).map f = sectionGroup (B.map q) (U.map q) := by
    rw [sectionGroup,sectionGroup,map_map,map_map]
    rfl
  rw [← he]
  exact card_map_dvd _ _

theorem project (q : G →* H) (hq : Function.Surjective q) (l : PrimeSeries G U) :
    PrimeSeries H (U.map q) := by
  induction l with
  | bot => rw [Subgroup.map_bot]; exact .bot
  | @step B U hb hu _ hl hp ih =>
    let _ := hb.map q hq
    let _ := hu.map q hq
    rcases (map_mono (f := q) hl.le).eq_or_lt with he|he
    · exact he ▸ ih
    apply step ih he
    have hne : sectionGroup (B.map q) (U.map q) ≠ ⊥ := by
      intro hh
      have h := (Subgroup.map_eq_bot_iff _).mp hh
      rw [QuotientGroup.ker_mk'] at h
      exact he.not_ge h
    have h := ((Nat.dvd_prime hp).mp (project_card (U := U) q)).resolve_left
      (mt (eq_bot_iff_card _).mpr hne)
    rwa [h]

theorem minimal [V.Normal] (hv : MinimalNormal V) (l : PrimeSeries G U)
    (h : V ≤ U) : (Nat.card V).Prime := by
  induction l with
  | bot => exact False.elim (hv.nontrivial (bot_unique h))
  | @step B U hb hu _ hl hp ih =>
    by_cases hvb : V ≤ B
    · exact ih hvb
    have hz := (hv.minimal (V ⊓ B) inferInstance inf_le_left).resolve_right
      (fun he => hvb (he.ge.trans inf_le_right))
    let q := QuotientGroup.mk' B
    have hi : Function.Injective (q.comp V.subtype) := by
      apply (MonoidHom.ker_eq_bot_iff _).mp
      apply (eq_bot_iff_forall _).mpr
      intro x hx
      have hx' : x.val ∈ B := (QuotientGroup.eq_one_iff _).mp hx
      exact Subtype.ext (mem_bot.mp (hz ▸ (show x.val ∈ V ⊓ B from ⟨x.property,hx'⟩)))
    have hm : Nat.card V = Nat.card (V.map q) := by
      have he := Subgroup.card_map_of_injective (K := (⊤ : Subgroup V)) hi
      rwa [Subgroup.map_top, Subgroup.card_top,MonoidHom.range_comp,subtype_range,eq_comm] at he
    have hd : Nat.card V ∣ Nat.card (sectionGroup B U) :=
      hm ▸ card_dvd_of_le (Subgroup.map_mono (f := q) h)
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (mt (eq_bot_iff_card _).mpr hv.nontrivial)
    rwa [he]

theorem supersolvable (l : PrimeSeries G ⊤) : Supersolvable G := by
  intro B U _ _ h
  have hl := project (QuotientGroup.mk' B) (QuotientGroup.mk'_surjective _) l
  rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)] at hl
  let _ := section_normal (B := B) (U := U)
  exact minimal h.section_minimal hl le_top

theorem of_chief (h : Supersolvable G) (l : ChiefSeries G U) : PrimeSeries G U := by
  induction l with
  | bot => exact .bot
  | step _ hc ih => exact .step ih hc.strict (h _ _ hc)

theorem iff [Finite G] : PrimeSeries G ⊤ ↔ Supersolvable G := by
  refine ⟨supersolvable,fun h => ?_⟩
  obtain ⟨l⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  exact of_chief h l

end PrimeSeries
end GI.Faithful
