import GITheory.Abelian.Preliminary.Double.Product
import GIReduce.Abelian.Preliminary.Split.Live

/-!
# Lifting lists and pairs to the common-top carrier

An out-of-fiber pair is replaced by the identity. This convention makes
the operation total on arbitrary service traces. It is never used for
a list that generates a subgroup of the common-top fiber.
-/

namespace GI.Abelian.Preliminary.Double

open Subgroup

variable {H : Type} {Q : Type*} [Group H] [Group Q] [DecidableEq Q]
    (θ : H →* Q) (s : List (H × H))

def enter (x : H × H) : Fiber θ :=
  if h : θ x.1 = θ x.2 then ⟨x,h⟩ else 1

theorem enter_val {x : H × H} (hx : x ∈ Fiber θ) : (enter θ x).val = x := by
  rw [enter,dite_eq_left (show θ x.1 = θ x.2 from hx)]

def lift := s.map (enter θ)

theorem lift_length : (lift θ s).length = s.length := List.length_map _

theorem lift_map (hs : listGroup s ≤ Fiber θ) :
    (lift θ s).map (Fiber θ).subtype = s := by
  rw [lift,List.map_map]
  calc
    _ = s.map id := List.map_congr_left fun x hx => enter_val θ (hs (subset_closure hx))
    _ = _ := List.map_id s

theorem lift_eq (hs : listGroup s ≤ Fiber θ) :
    listGroup (lift θ s) = (listGroup s).subgroupOf (Fiber θ) := by
  have he : (listGroup (lift θ s)).map (Fiber θ).subtype = listGroup s := by
    rw [← listGroup_map,lift_map θ s hs]
  rw [← he,subgroupOf,comap_map_eq_self_of_injective (Fiber θ).subtype_injective]

def doubled (l : List H) := lift θ (productGenerators l l)

theorem doubled_eq {l : List H} (hl : listGroup l ≤ θ.ker) :
    listGroup (doubled θ l) = ((listGroup l).prod (listGroup l)).subgroupOf (Fiber θ) := by
  rw [doubled,lift_eq _ _ (Split.doubled_le θ hl),listGroup_product]

omit [DecidableEq Q] in
theorem top_ker : (top θ).ker = (θ.ker.prod θ.ker).subgroupOf (Fiber θ) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx,(top_right θ x).symm.trans (MonoidHom.mem_ker.mp hx)⟩
  exact fun hx => hx.1

def roots (l a : List H) := a.map (fun x => (x,x)) ++ productGenerators [] l

omit [DecidableEq Q] in
theorem roots_eq {l a : List H} (hl : listGroup l = θ.ker) (ha : listGroup a = ⊤) :
    listGroup (roots l a) = Fiber θ := by
  rw [roots,listGroup_append,listGroup_product,hl,
    show listGroup ([] : List H) = ⊥ by simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    rfl
  rw [List.map_map]
  change listGroup (a.map id) = ⊤
  rw [List.map_id,ha]

theorem roots_full {l a : List H} (hl : listGroup l = θ.ker) (ha : listGroup a = ⊤) :
    listGroup (lift θ (roots l a)) = ⊤ := by
  rw [lift_eq _ _ (roots_eq θ hl ha).le,roots_eq θ hl ha,subgroupOf_self]

end GI.Abelian.Preliminary.Double
