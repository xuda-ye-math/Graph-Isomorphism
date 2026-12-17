import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Finish

/-!
# Agreement with the original linked program

Using the ordinary marked comparison gives the same query tree.
This includes the local charges and the requests made after an
incorrect reply, including the branches which fail the screen.
-/

namespace GI.Faithful.Linked.Input.Routed

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G] {d m s k n l a : ℕ}
    {t : Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (R : t.Routed A F c r p a) (T : Tables.Reduction r d)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ)

theorem turns_turn : (R.turns T).turn i b u = t.turn A T R i b u := rfl

theorem turns_walk : (R.turns T).walk i b u = t.walk A T R i b u := by
  induction u with
  | zero => rfl
  | succ v ih => rw [Turns.walk, walk, ih, R.turns_turn]

theorem turns_branch (v : Fin k) : (R.turns T).callBranch i v = t.callBranch A T R i v := by
  unfold Turns.callBranch callBranch
  cases t.transporter i v with
  | none => rfl
  | some z => simp only [R.turns_walk]

theorem turns_solve : (R.turns T).solve = t.linked A T R := by
  have hb : (R.turns T).callBranch = t.callBranch A T R :=
    funext fun x => funext fun y => R.turns_branch T x y
  unfold Turns.solve Turns.matrixQuery Input.linked matrixQuery
  rw [hb]

end GI.Faithful.Linked.Input.Routed
