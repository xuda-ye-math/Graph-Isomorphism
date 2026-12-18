import Isomorphism.SingleExponential.Auxiliary.SmallTable.Diagonal

/-!
# Reduction to a positive number of faithful letters

The machine tests the visible degree once. Without letters it returns
the diagonal answer. Otherwise it calls a solver that may assume a
positive degree, on the same problem and with the same visible data.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful

/-- A table solver for groups with at least one faithful letter. -/
structure Positive where
  run : ∀ q : Problem, 0 < q.s → Tables.Answer q.G
  good : ∀ (q : Problem) (h : 0 < q.s), q.t.Good q.s (run q h)
  physical : ∀ {α : Type} {Γ : Formula.Context α} {q : α → Problem} (hs : ∀ a, 0 < (q a).s),
    Visible Γ q → Word Γ (fun a => Solvable.reply (q a).u (run (q a) (hs a)))

namespace Positive

variable (p : Positive)

def answer (q : Problem) : Tables.Answer q.G :=
  if h : q.s = 0 then q.diagonal else p.run q (Nat.pos_of_ne_zero h)

theorem answer_zero (q : Problem) (h : q.s = 0) : p.answer q = q.diagonal := dite_eq_left h

theorem answer_pos (q : Problem) (h : q.s ≠ 0) :
    p.answer q = p.run q (Nat.pos_of_ne_zero h) := dite_eq_right h

theorem answer_good (q : Problem) : q.t.Good q.s (p.answer q) := by
  by_cases h : q.s = 0
  · rw [p.answer_zero q h]
    exact q.diagonal_good h
  · rw [p.answer_pos q h]
    exact p.good q _

theorem answer_word {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q) :
    Word Γ (fun a => Solvable.reply (q a).u (p.answer (q a))) := by
  apply cases_word (bit_isZero h.degree)
  · let e := @Subtype.val α (fun a => (q a).s = 0)
    have hv := h.weaken (Δ := Γ.reindex e) (f := e) ⟨id,fun _ _ => rfl⟩
    exact Word.congr hv.diagonal fun a =>
      congrArg (Solvable.reply (q a.val).u) (p.answer_zero (q a.val) a.property).symm
  · let e := @Subtype.val α (fun a => ¬(q a).s = 0)
    have hv := h.weaken (Δ := Γ.reindex e) (f := e) ⟨id,fun _ _ => rfl⟩
    exact Word.congr (p.physical (q := q ∘ e) (fun a => Nat.pos_of_ne_zero a.property) hv) fun a =>
      congrArg (Solvable.reply (q a.val).u) (p.answer_pos (q a.val) a.property).symm

/-- The complete service, with the degree test in front. -/
def solver : Solver where
  run := p.answer
  good := p.answer_good
  physical h := p.answer_word h

end Positive

end GI.RAM.Auxiliary.SingleExponential.SmallTable
