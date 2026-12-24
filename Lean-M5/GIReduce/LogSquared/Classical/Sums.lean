import GIReduce.LogSquared.Classical.Requests
import GITheory.LogSquared.Classical.Vector

/-!
# Computing the two finite sums of one pass

For the second sum add the differences y - g y. This charges the
integer multiple of y by additions, without a scalar oracle.
-/

namespace GI.LogSquared.Classical.Natural.Sums
open Module Multiplicative

universe u
inductive Op (G : Type*) (V : Type u)
  | move (g : G) (x : V)
  | plus (x y : V)
  | minus (x y : V)
  | zero (x : V)

variable {G K : Type*} {V : Type u}

def Reply : Op G V → Type u
  | .move .. | .plus .. | .minus .. => V
  | .zero .. => ULift.{u} Bool

abbrev Plan (G : Type*) (V : Type u) := Query (Reply (G := G) (V := V))

variable [Group G] [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (ρ : G →* (V ≃ₗ[K] V))

def service : ∀ q : Op G V, Reply q
  | .move g x => ρ g x
  | .plus x y => (x+y : V)
  | .minus x y => (x-y : V)
  | .zero x => ⟨decide (x = 0)⟩

def move (g : G) (x : V) : Plan G V V := .ask (.move g x) .done
def plus (x y : V) : Plan G V V := .ask (.plus x y) .done
def delta (g : G) (x : V) : Plan G V V :=
  (move g x).bind fun y => .ask (.minus x y) .done

def total {α : Type*} (f : α → Plan G V V) : List α → Plan G V V
  | [] => .done 0
  | a::l => (f a).bind fun x => (total f l).bind (plus x)

theorem total_spec {α : Type*} {f : α → Plan G V V} {g : α → V} {n : ℕ}
    (hf : ∀ a, Counted (service ρ) (f a) (g a) n) (l : List α) :
    Counted (service ρ) (total f l) (l.map g).sum (l.length*(n+1)) := by
  induction l with
  | nil => exact Counted.ret _ _ _
  | cons a l ih =>
    rw [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_ * _),Nat.add_assoc,Nat.add_comm 1]
    refine (hf a).bind ?_
    refine ih.bind ?_
    exact ⟨rfl,le_rfl⟩

structure Enumeration (α : Type*) where
  items : List α
  distinct : items.Nodup
  full : ∀ a, a ∈ items

theorem all_spec {α : Type*} [Fintype α] {f : α → Plan G V V} {g : α → V} {n : ℕ}
    (hf : ∀ a, Counted (service ρ) (f a) (g a) n) (l : Enumeration α) :
    Counted (service ρ) (total f l.items) (∑ a : α, g a) (Fintype.card α*(n+1)) := by
  classical
  have he : l.items.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.mpr (l.full a)
  have hl := List.toFinset_card_of_nodup l.distinct
  rw [he,Finset.card_univ] at hl
  rw [hl]
  exact (total_spec ρ hf _).replace (by rw [← List.sum_toFinset _ l.distinct,he])

theorem move_spec (g : G) (x : V) :
    Counted (service ρ) (move g x) (ρ g x) 1 := ⟨rfl,le_rfl⟩

theorem delta_spec (g : G) (x : V) :
    Counted (service ρ) (delta g x) (x - ρ g x) 2 := ⟨rfl,le_rfl⟩

end GI.LogSquared.Classical.Natural.Sums

