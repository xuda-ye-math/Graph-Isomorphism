import GITheory.Group.Height.Outer.Catalog
import GITheory.Group.Height.Outer.Section

/-!
# The numerical form of the remaining outer estimate

The maximum of the subgroup heights is bounded by an integer square
root. The same condition tests all sections, since a quotient never
increases the height. Both directions avoid the subgroup closure theorem.
-/

namespace GI.Height.OuterBudget

open GI.Simple

variable {T : Type} [Group T] [Finite T]

theorem low_iff :
    Low T ↔ ∀ U : Subgroup (Outer T), height U ^ 2 ≤ 256 * max (2^64) (volume T) := by
  constructor
  · rintro ⟨e,hb,hf⟩ U
    exact (Nat.pow_le_pow_left (height.le_iff.mpr (hf U)) 2).trans hb
  intro h
  refine ⟨Nat.sqrt (256 * max (2^64) (volume T)),Nat.le_sqrt'.mp le_rfl,?_⟩
  exact fun U => height.le_iff.mp (Nat.le_sqrt'.mpr (h U))

theorem low_iff_sections :
    Low T ↔ ∀ (S : Type) [Group S] [Finite S], IsSection (Outer T) S →
      height S ^ 2 ≤ 256 * max (2^64) (volume T) := by
  refine ⟨fun h _ _ _ hs => h.section hs,fun h => low_iff.mpr ?_⟩
  exact fun U => h U ⟨U,MonoidHom.id U,Function.surjective_id⟩

theorem estimates_iff_large :
    Estimates ↔ ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S →
        ∀ U : Subgroup (Outer S), height U ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card S)) := by
  constructor
  · intro h S _ _ _ _ _ _
    rw [← volume.simple S]
    exact low_iff.mp (h S)
  intro h
  apply Estimates.of_large
  intro S _ _ _ _ ha hs
  rw [low_iff,volume.simple S]
  exact h S ha hs

end GI.Height.OuterBudget
