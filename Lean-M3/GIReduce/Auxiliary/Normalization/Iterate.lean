import GIReduce.Auxiliary.Normalization.Combine

/-!
# Iterate the restriction procedure

The same step and the same list of children drive the recursion and
the node count. Every proper restriction resumes the local inspection
with the current cells and the original threshold.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

variable {T : Set G} (D : Data π) (a : Selector π s) (r : Procedure π s T)

namespace Step

variable {x : Path π s}

def children : Step T x → List (Path π s)
  | .done .. => []
  | .descend ys .. => ys

omit [DecidableEq G] [Fintype X] in
theorem drop (p : Step T x) : ∀ y ∈ p.children, y.frame.rank < x.frame.rank := by
  cases p with
  | done => simp [children]
  | descend _ _ h _ => exact h

omit [DecidableEq G] [Fintype X] in
theorem priced (p : Step T x) :
    ∀ y ∈ p.children, p.children.length * 2^y.frame.budget ≤ 2^x.frame.budget := by
  cases p with
  | done => simp [children]
  | descend _ _ _ h => exact h

def finish (ht : TernaryClosed T) (p : Step T x)
    (get : ∀ y : {y // y ∈ p.children}, Output (y.val.target T)) : Output (x.target T) := by
  cases p with
  | done z h hs => exact ⟨z,h,hs⟩
  | descend ys he _ _ => exact Output.combine D (x.closed ht) ys get he

end Step

def next (x : Path π s) := (Step.choose D x a r).children

noncomputable def tree : Selection.Tree (Path π s) where
  rank x := x.frame.rank
  next := next D a r
  smaller x := (Step.choose D x a r).drop

def run (ht : TernaryClosed T) (x : Path π s) : Output (x.target T) :=
  let p := Step.choose D x a r
  p.finish D ht fun y => run ht y.val
termination_by x.frame.rank
decreasing_by exact (Step.choose D x a r).drop _ y.property

noncomputable def visits := (tree D a r).total fun _ => 1

theorem visits_bound (x : Path π s) :
    visits D a r x ≤ (x.frame.rank+1) * 2^x.frame.budget := by
  have h := (tree D a r).bound (fun _ => 1) (fun y => 2^y.frame.budget)
    (fun y => y.frame.bank_pos) (fun y => (Step.choose D y a r).priced)
    (fun _ => le_rfl) x
  rw [mul_one] at h
  exact h

end GI.Auxiliary.Normalization
