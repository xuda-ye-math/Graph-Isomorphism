import GITheory.Bound.Rows.Coordinate

/-!
# Detecting the unique row with a single marked element

A nonidentity member of a coordinate determines its row. Indeed,
the intersection with each projected row is a normal subgroup of
the simple coordinate. One finite scan therefore suffices.
-/

namespace GI.Faithful.Rows

open GI.Simple Subgroup

variable {G T ι : Type*} [Group G] [Group T] {E : Subgroup G}
    (e : E ≃* (ι → T)) [DecidableEq ι]

def mark (t : T) (i : ι) : G := value e (Pi.mulSingle i t)

theorem mark_mem (t : T) (i : ι) : mark e t i ∈ component e i :=
  ⟨_,mem_factor.mpr (fun _ h => Pi.mulSingle_eq_of_ne h _),rfl⟩

theorem mark_ne {t : T} (ht : t ≠ 1) (i : ι) : mark e t i ≠ 1 := by
  intro he
  have hx := (value_injective e) (he.trans (map_one (value e)).symm)
  exact ht (by simpa only [Pi.mulSingle_eq_same,Pi.one_apply] using congrFun hx i)

variable [E.Normal] [IsSimpleGroup T] [Group.IsPerfect T] {m : ℕ}

structure Assignment (e : E ≃* (ι → T)) (m : ℕ) where
  rows : Fin m → Subgroup G
  commute : ∀ i j, i ≠ j → ⁅rows i,rows j⁆ = ⊥
  full : E ≤ ⨆ i, rows i
  member : ∀ i : Fin m, DecidablePred (· ∈ rows i)
  marker : T
  nontrivial : marker ≠ 1

namespace Assignment

variable {e} (A : Assignment e m)

omit [E.Normal] [Group.IsPerfect T] in
theorem mark_iff (i : ι) (r : Fin m) :
    mark e A.marker i ∈ A.rows r ↔ component e i ≤ A.rows r := by
  refine ⟨fun h => ?_,fun h => h (mark_mem e _ _)⟩
  have hn := (component_le e i).trans (A.full.trans (join_normalizes A.rows A.commute r))
  have := normal_subgroupOf_of_le_normalizer hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((A.rows r).subgroupOf (component e i)) with he | he
  · have hz := (subgroupOf_eq_bot.mp he).le_bot
      (show mark e A.marker i ∈ A.rows r ⊓ component e i from ⟨h,mark_mem e _ _⟩)
    exact False.elim (mark_ne e A.nontrivial i (mem_bot.mp hz))
  exact subgroupOf_eq_top.mp he

def test (i : ι) (r : Fin m) := mark e A.marker i ∈ A.rows r

instance (i : ι) : DecidablePred (A.test i) := fun r => A.member r _

theorem available (i : ι) : ∃ r, A.test i r := by
  obtain ⟨r,hr,_⟩ := located e A.rows A.commute A.full i
  exact ⟨r,(A.mark_iff i r).mpr hr⟩

def slot (i : ι) : Fin m := Fin.find (A.test i) (A.available i)

theorem slot_le (i : ι) : component e i ≤ A.rows (A.slot i) :=
  (A.mark_iff i _).mp (Fin.find_spec (A.available i))

theorem slot_iff (i : ι) (r : Fin m) : A.slot i = r ↔ component e i ≤ A.rows r :=
  ⟨fun he => he ▸ A.slot_le i,fun h =>
    (located e A.rows A.commute A.full i).unique (A.slot_le i) h⟩

theorem equivariant (g : G) {i j : ι} (hg : Moves (conjugation e g) i j)
    {r : Fin m} (hr : ∀ x ∈ A.rows (A.slot i), g * x * g⁻¹ ∈ A.rows r) :
    A.slot j = r := by
  apply (A.slot_iff _ _).mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := moved e g hg x hx
  exact hr y (A.slot_le _ hy)

end Assignment
end GI.Faithful.Rows
