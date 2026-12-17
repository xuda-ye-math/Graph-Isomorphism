import GIReduce.Auxiliary.Normalization.Letters

/-!
# A transitivity check using a single orbit

The orbit of the first active letter either gives a proper invariant
split or certifies transitivity on the current cell.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X} {s : ℕ}

namespace Path

variable (x : Path π s) (D : Data π) (u : Focus x.frame)

def start : u.cell.points :=
  (u.cell.letters D.letters).head (List.ne_nil_of_length_pos
    (by rw [u.cell.listed_size]; exact u.valid.pos))

def orbit : Finset X :=
  let a := x.start D u
  ((Sift.orbitReps (RightAction.ofPerm u.action) a x.localList).map
    fun g => (u.action g⁻¹ a).val).toFinset

theorem in_orbit (y : X) :
    y ∈ x.orbit D u ↔ ∃ g : x.frame.K, π g.val (x.start D u).val = y := by
  rw [orbit,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨g,_,he⟩
    exact ⟨g⁻¹,he⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨r,hr,e⟩ := Sift.orbitReps_complete (RightAction.ofPerm u.action) (x.start D u)
      x.localList (show g⁻¹ ∈ listGroup x.localList by rw [x.local_top]; exact Subgroup.mem_top _)
    rw [RightAction.ofPerm_act,RightAction.ofPerm_act,← map_inv,← map_inv,inv_inv] at e
    exact ⟨r,hr,congrArg Subtype.val e⟩

theorem stable (g : G) (hg : g ∈ x.frame.K) (y : X) :
    π g y ∈ x.orbit D u ↔ y ∈ x.orbit D u := by
  rw [x.in_orbit,x.in_orbit]
  constructor
  · rintro ⟨t,he⟩
    refine ⟨(⟨g,hg⟩ : x.frame.K)⁻¹*t,?_⟩
    simp [map_mul,he]
  · rintro ⟨t,rfl⟩
    exact ⟨(⟨g,hg⟩ : x.frame.K)*t,by simp⟩

def intransitive (h : x.orbit D u ≠ u.cell.points) : Witness x.frame := by
  have hs : x.orbit D u ⊆ u.cell.points := by
    intro y hy
    obtain ⟨g,rfl⟩ := (x.in_orbit D u y).mp hy
    exact (u.valid.stable g.val g.property _).mpr (x.start D u).property
  have ha : (x.orbit D u).Nonempty := by
    exact ⟨_,(x.in_orbit D u _).mpr ⟨1,rfl⟩⟩
  exact u.cut _ ha (lt_of_le_of_ne hs h) (x.stable D u)

theorem transitive (h : x.orbit D u = u.cell.points) :
    (RightAction.ofPerm u.action).Transitive := by
  have hr (y : u.cell.points) : ∃ g : x.frame.K, u.action g (x.start D u) = y := by
    obtain ⟨g,he⟩ := (x.in_orbit D u y.val).mp (h.symm ▸ y.property)
    exact ⟨g,Subtype.ext he⟩
  intro a b
  obtain ⟨g,rfl⟩ := hr a
  obtain ⟨k,rfl⟩ := hr b
  exact ⟨g*k⁻¹,by simp⟩

end Path

end GI.Auxiliary.Normalization
