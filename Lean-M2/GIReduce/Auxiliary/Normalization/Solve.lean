import GIReduce.Auxiliary.Normalization.Count
import GIReduce.Auxiliary.Normalization.Diagonal

/-!
# Repeated restrictions on arbitrary permutation groups

The input to the procedure has verified coordinates in a full direct
product of alternating groups. The construction of the coordinates,
all decisions on partition changes, the choice of representatives and
the recombination of solutions are internal to this reduction.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

open GI.FiniteAlgebra.Transport

namespace Path

variable (x : Path π s) (D : Data π)

def survey : (l : List (Cell X)) → (h : l ⊆ x.frame.cells) →
    Witness x.frame ⊕ PLift (∀ c, ∀ hc : c ∈ l, x.frame.Ready c (h hc))
  | [], _ => .inr ⟨by simp⟩
  | c :: l, h =>
    match x.inspect D (x.focus c (h List.mem_cons_self)) with
    | .inl b => .inl b
    | .inr hr =>
      match survey l (fun _ hm => h (List.mem_cons_of_mem c hm)) with
      | .inl b => .inl b
      | .inr hs => .inr ⟨by
          intro d hd
          rcases List.mem_cons.mp hd with rfl|e
          · exact hr.down
          · exact hs.down d e⟩

end Path

namespace Data

variable (D : Data π)

def select : Selector π s := fun x =>
  match x.survey D x.frame.cells (List.Subset.refl _) with
  | .inl b => .inl b
  | .inr h =>
    match x.separate D with
    | .inl b => .inl b
    | .inr hh => .inr ⟨h.down,hh.down⟩

variable (l : List G) (hl : listGroup l = ⊤)
  {T : Set G} (ht : TernaryClosed T) (r : Procedure π (Fintype.card X) T)

def normalize := D.solve l hl ht D.select r

noncomputable def visits := D.nodes l hl D.select r

theorem normalize_exact : answers (D.normalize l hl ht r).answer = T :=
  (D.normalize l hl ht r).exact

theorem normalize_short : GI.Position.BudgetTest.Short (D.normalize l hl ht r).answer :=
  (D.normalize l hl ht r).short

theorem normalize_bound : D.visits l hl r ≤
    2^(8+118*(Fintype.card X*loglogUp (Fintype.card X))) := D.nodes_bound l hl D.select r

end Data

end GI.Auxiliary.Normalization
