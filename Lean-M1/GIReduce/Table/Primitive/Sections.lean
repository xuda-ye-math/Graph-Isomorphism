import GITheory.Table.Block.Sections
import GIReduce.Table.Primitive.Solvable
import GIReduce.Table.Primitive.Nilpotent

/-!
# Conditions on the induced row groups alone

It suffices to check the permutation image on each orbit separately.
The kernel can be arbitrary in the original composition-factor class.
Conditions on different orbits may be combined freely. Each local test
continues to use the image cap for the original input.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s k n c : ℕ} {ρ : RightAction G (Fin n)}
    (R : Numbered d s G) (t : Tables.Input G)

namespace Hierarchy

variable (H : Hierarchy ρ)

theorem short_nilpotent_image [hs : Group.IsNilpotent ρ.toPerm.range] (hc : GammaHat d G) :
    H.Short d := by
  revert hs
  induction H with
  | single => intro; trivial
  | layer p hp hm up ih =>
    intro hs
    have := p.parent_section.nilpotent
    refine ⟨fun a => ?_, ih⟩
    have := (p.child_section a).nilpotent
    exact Image.short_of_nilpotent_image _ (hp a) (hc.subgroup _)

theorem available_small_image (h : Nat.card ρ.toPerm.range ≤ limit R t k) :
    H.available R t k := by
  induction H with
  | single => rfl
  | layer p hp hm up ih =>
    rw [available_layer]
    exact ⟨fun a => (p.local_iff R t a).mpr (Or.inr ((p.child_section a).card_le.trans h)),
      ih (p.parent_section.card_le.trans h)⟩

theorem available_solvable_image [hs : Group.IsSolvable ρ.toPerm.range] (hn : n ≤ t.rows)
    (hl : n ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) : H.available R t k := by
  revert hs
  induction H with
  | single => intro; rfl
  | layer p hp hm up ih =>
    intro hs
    have := p.parent_section.solvable
    rw [available_layer]
    refine ⟨fun a => ?_, ih (p.parent_count.trans hn) (p.parent_count.trans hl)⟩
    have := (p.child_section a).solvable
    exact p.local_of_window R t a hn (hp a) (Image.base_of_solvable_image _ (hp a))
      (window_of_degree ((p.count_le a).trans hl) hk)

end Hierarchy

namespace Input

theorem orbit_section (i : Fin t.rows) : IsSection t.action.toPerm.range
    (t.orbit R i).action.toPerm.range :=
  (Roster.orbit t.action R.gens R.generated i).section_image

theorem short_nilpotent_image [Group.IsNilpotent t.action.toPerm.range] : t.shortHierarchy R := by
  rw [shortHierarchy_iff]
  intro i
  have := (t.orbit_section R i).nilpotent
  exact (t.hierarchy R i).short_nilpotent_image R.classBound

theorem available_small_image (h : Nat.card t.action.toPerm.range ≤ limit R t k) :
    t.Available R k :=
  fun i => (t.hierarchy R i).available_small_image R t ((t.orbit_section R i).card_le.trans h)

theorem available_solvable_image [Group.IsSolvable t.action.toPerm.range]
    (hl : ∀ i, (t.orbit R i).rows ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) : t.Available R k := by
  intro i
  have := (t.orbit_section R i).solvable
  exact (t.hierarchy R i).available_solvable_image R t (Forest.orbit_le R t i) (hl i) hk

theorem available_mixed (hd : 5 ≤ d)
    (h : ∀ i, let u := t.orbit R i
      u.rows ≤ d ∨ 97 * u.rows ≤ logThreshold d k (t.measure R) ∨
      Nat.card u.action.toPerm.range ≤ limit R t k ∨ Group.IsNilpotent u.action.toPerm.range ∨
      (Group.IsSolvable u.action.toPerm.range ∧ ∃ c : ℕ, u.rows ≤ (d + 2) ^ c ∧ c ^ 2 ≤ k + 1)) :
    t.Available R k := by
  intro i
  let H := t.hierarchy R i
  rcases h i with h | h | h | h | ⟨_, c, h, hk⟩
  · exact H.available_of_short R t (H.short_of_rows h)
  · exact H.available_of_points R t hd h
  · exact H.available_small_image R t h
  · exact H.available_of_short R t (H.short_nilpotent_image R.classBound)
  · exact H.available_solvable_image R t (Forest.orbit_le R t i) h hk

end Input

end GI.Tables

namespace GI.Graph.Payload

open GI.Faithful GI.Tables

variable {c d : ℕ} {p : Parameters} (w : Payload) (h : GammaHat d w.baseGroup)
    (hd : 5 ≤ d) (S : Services p d) (e k : ℕ)

theorem automatic_nilpotent_rows [Group.IsNilpotent w.rowAction.toPerm.range]
    (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d := by
  have hnil : Group.IsNilpotent (w.table h).action.toPerm.range :=
    inferInstanceAs (Group.IsNilpotent w.rowAction.toPerm.range)
  exact w.automatic_cost h hd S e k
    ((w.table h).available_of_short _ ((w.table h).short_nilpotent_image _)) hc hp

theorem automatic_small_rows (hsize : Nat.card w.rowAction.toPerm.range ≤
    limit (w.base h) (w.table h) k) (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d :=
  w.automatic_cost h hd S e k ((w.table h).available_small_image _ hsize) hc hp

theorem automatic_solvable_rows [Group.IsSolvable w.rowAction.toPerm.range]
    (hl : ∀ i, ((w.table h).orbit (w.base h) i).rows ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1)
    (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d := by
  have hsol : Group.IsSolvable (w.table h).action.toPerm.range :=
    inferInstanceAs (Group.IsSolvable w.rowAction.toPerm.range)
  exact w.automatic_cost h hd S e k ((w.table h).available_solvable_image _ hl hk) hc hp

end GI.Graph.Payload
