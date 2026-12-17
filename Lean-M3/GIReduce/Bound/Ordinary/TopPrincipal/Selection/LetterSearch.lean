import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Letters
import GITheory.Group.Classification.Size

/-!
# Recovering both directions of a moving letter map

The table contains the images of at most d^3 ordered triples in the
source alphabet. No query to the inverse automorphism is needed. A
letter pair is matched exactly when the two fixed-point columns agree.
The two natural models may have different index types in the input.
-/

namespace GI.Vector.Coordinates.LetterSearch

open GI.Tables.Label.Decode

variable {n m : ℕ}

def triples (n : ℕ) := List.finRange n ×ˢ List.finRange n ×ˢ List.finRange n

def table (e : Alt n ≃* Alt m) : List (Alt n × Alt m) :=
  (triples n).map fun t =>
    let g := cycle t.1 t.2.1 t.2.2
    (g,e g)

theorem table_length (e : Alt n ≃* Alt m) : (table e).length = n ^ 3 := by
  rw [table,triples,List.length_map,List.length_product,List.length_product,
    List.length_finRange,pow_succ,sq,mul_assoc]

def matchesPair (t : List (Alt n × Alt m)) (x : Fin n) (y : Fin m) : Bool :=
  t.all fun u => decide (u.1.val x = x ↔ u.2.val y = y)

theorem test_iff (e : Alt n ≃* Alt m) (x : Fin n) (y : Fin m) :
    matchesPair (table e) x y = true ↔
      ∀ a b c, (cycle a b c).val x = x ↔ (e (cycle a b c)).val y = y := by
  rw [matchesPair,List.all_eq_true]
  constructor
  · intro h a b c
    have ht : (a,b,c) ∈ triples n := by simp [triples]
    exact of_decide_eq_true (h _ (List.mem_map_of_mem ht))
  intro h z hz
  obtain ⟨⟨a,b,c⟩,_,rfl⟩ := List.mem_map.mp hz
  exact decide_eq_true (h a b c)

variable (hn : 7 ≤ n) (hm : 7 ≤ m) (e : Alt n ≃* Alt m)

include hn in
theorem matches_iff (f : Fin n ≃ Fin m) (hf : f.altCongrHom = e) (x : Fin n) (y : Fin m) :
    matchesPair (table e) x y = true ↔ f x = y := by
  have hx (u : Fin n) : GI.Alternating.Corresponds e u (f u) := by
    rw [← hf]
    exact GI.Alternating.of_relabel f u
  rw [test_iff]
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := f.surjective y
    by_contra hne
    obtain ⟨a,b,ha,hb⟩ := distinguish hn (show x ≠ z from fun he => hne (congrArg f he))
    exact hb ((hx z _).mpr ((h _ _ _).mp ha))
  rintro rfl
  exact fun _ _ _ => hx x _

def forward (t : List (Alt n × Alt m)) (x : Fin n) : Fin m :=
  ((List.finRange m).find? (matchesPair t x)).getD ⟨0,by omega⟩

def backward (t : List (Alt n × Alt m)) (y : Fin m) : Fin n :=
  ((List.finRange n).find? fun x => matchesPair t x y).getD ⟨0,by omega⟩

include hn in
theorem forward_eq (f : Fin n ≃ Fin m) (hf : f.altCongrHom = e) (x : Fin n) :
    forward hm (table e) x = f x := by
  unfold forward
  cases he : (List.finRange m).find? (matchesPair (table e) x) with
  | none =>
    exact (List.find?_eq_none.mp he _ (List.mem_finRange (f x))
      ((matches_iff hn e f hf x _).mpr rfl)).elim
  | some y => exact ((matches_iff hn e f hf x y).mp (List.find?_some he)).symm

theorem backward_eq (f : Fin n ≃ Fin m) (hf : f.altCongrHom = e) (y : Fin m) :
    backward hn (table e) y = f.symm y := by
  unfold backward
  cases he : (List.finRange n).find? fun x => matchesPair (table e) x y with
  | none =>
    exact (List.find?_eq_none.mp he _ (List.mem_finRange (f.symm y))
      ((matches_iff hn e f hf _ _).mpr (f.apply_symm_apply y))).elim
  | some x =>
    have h := List.find?_some he
    exact f.eq_symm_apply.mpr ((matches_iff hn e f hf x y).mp h)

include hn hm in
private theorem exists_letters : ∃ f : Fin n ≃ Fin m, f.altCongrHom = e := by
  have ha : 7 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  have hb : 7 ≤ Nat.card (Fin m) := by rwa [Nat.card_fin]
  exact (GI.Alternating.natural ha (GI.Alternating.same_degree (by omega) (by omega) e) e).exists

def compute : Fin n ≃ Fin m :=
  let t := table e
  { toFun := forward hm t
    invFun := backward hn t
    left_inv := fun x => by
      obtain ⟨f,hf⟩ := exists_letters hn hm e
      exact (congrArg (backward hn t) (forward_eq hn hm e f hf x)).trans
        ((backward_eq hn e f hf (f x)).trans (f.symm_apply_apply x))
    right_inv := fun y => by
      obtain ⟨f,hf⟩ := exists_letters hn hm e
      exact (congrArg (forward hm t) (backward_eq hn e f hf y)).trans
        ((forward_eq hn hm e f hf (f.symm y)).trans (f.apply_symm_apply y)) }

theorem compute_eq (f : Fin n ≃ Fin m) (hf : f.altCongrHom = e) :
    compute hn hm e = f := Equiv.ext (forward_eq hn hm e f hf)

end GI.Vector.Coordinates.LetterSearch
