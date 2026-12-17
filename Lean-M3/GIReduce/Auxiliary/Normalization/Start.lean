import GIReduce.Auxiliary.Normalization.Iterate

/-!
# Entry and exit of the permutation phase

The initial coloring is charged once. Calling the procedure on a
normalized subgroup never restarts this coloring.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

namespace Data

variable (D : Data π) (l : List G) (hl : listGroup l = ⊤)

local notation "n" => Fintype.card X

abbrev initial := Initial.frame π D.letters D.inj

def first : Packet D.initial.K l.length :=
  let : Finite G := D.finite
  let c := Initial.color D.letters
  Packet.build D.initial.K (fun g => decide ((dye π (threshold n)).act c g = c))
    (fun _ => decide_eq_true_iff) l hl _ (Initial.index _ _ D.inj)

def starts : List (Path π n) :=
  let P := D.first l hl
  let x := Path.make D D.initial P.gens P.top 1
  P.tails.map fun t => { x with z := t }

theorem first_count : (D.starts l hl).length ≤ 2^(bits n*n) := by
  rw [starts,List.length_map]
  exact (D.first l hl).count.trans (Initial.index _ _ D.inj)

theorem first_cover (T : Set G) : (⋃ x ∈ D.starts l hl, x.target T) = T := by
  ext g
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_,_,h⟩ => h.1,fun h => ?_⟩
  obtain ⟨t,ht,he⟩ := (D.first l hl).covers g
  exact ⟨_,List.mem_map_of_mem ht,h,he⟩

variable {T : Set G} (ht : TernaryClosed T) (a : Selector π (Fintype.card X)) (r : Procedure π (Fintype.card X) T)

def solve : Output T :=
  Output.combine D ht (D.starts l hl)
    (fun x => run D a r ht x.val) (D.first_cover l hl T)

noncomputable def nodes := 1 + ((D.starts l hl).map (visits D a r)).sum

end Data

end GI.Auxiliary.Normalization
