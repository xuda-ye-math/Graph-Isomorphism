import Isomorphism.Quartic.Graph.Lower.Routines

/-!
# A polynomial charge for the controller

The size of the queued jobs is bounded by the time spent generating
them, plus the length of the source. The replies are independently
bounded by compactness. These estimates cover both compiled routines
and the stack operations for every row and label.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)

def capacity (m : ℕ) :=
  Case.budget H m + (start H).A * Case.budget H m ^ (start H).b

def response (m : ℕ) := (2 + capacity H m) * Case.budget H m

def allowance (m : ℕ) :=
  capacity H m + response H m + (finish H).A * response H m ^ (finish H).b

def payment (I : ImposeBlock deg k r) (m : ℕ) := I.A * m ^ I.b

def price (m : ℕ) :=
  capacity H m * payment I m + Segments.overhead (allowance H m)

theorem price_poly : Poly (price H I) := by
  have u := Case.budget_poly H
  have v : Poly (capacity H) :=
    u.add ((Poly.const _).mul (First.Stage.power u _))
  have w : Poly (response H) := ((Poly.const 2).add v).mul u
  have y : Poly (allowance H) :=
    (v.add w).add ((Poly.const _).mul (First.Stage.power w _))
  have z : Poly (payment I) := (Poly.const _).mul (First.Stage.power Poly.input _)
  exact (v.mul z).add (Segments.overhead_poly.comp y)

theorem price_bound :
    ∃ A b : ℕ, ∀ m, 1 ≤ m → price H I m ≤ A * m ^ b := by
  obtain ⟨a,b,h⟩ := price_poly H I
  refine ⟨a * 2 ^ b, b, fun m hm => (h m).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem capacity_le (m : ℕ) : capacity H m ≤ allowance H m :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem budget_le (m : ℕ) : Case.budget H m ≤ allowance H m :=
  (Nat.le_add_right _ _).trans (capacity_le H m)

theorem response_le (m : ℕ) : response H m ≤ allowance H m :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

private theorem item_count {Q : Type} (ts : List (Segments.Task Q)) :
    ts.length ≤ (ts.flatMap (Segments.item ∘ Segments.Task.item)).length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    have hp : 1 ≤ (Segments.item t.item).length := by
      cases t.item with
      | none => exact Nat.succ_pos _
      | some z => exact Nat.succ_pos _
    rw [List.length_cons, Nat.add_comm, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add hp ih

variable (a : Round r)

theorem source_length : (a.input H).length + 1 ≤ Case.budget H a.j.M :=
  a.j.layer_length H a.B _ a.ρ a.c a.fits a.rows a.compact

theorem items_length (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    ((a.tasks H E F).flatMap (Segments.item ∘ Segments.Task.item)).length ≤ capacity H a.j.M := by
  change ((a.tasks H E F).flatMap (fun t => Segments.item t.item)).length ≤ _
  rw [← List.flatMap_map Segments.Task.item Segments.item, tasks_items]
  simp only [waiting, Affine.Control.middle, Affine.Control.tag, Segments.state,
    List.length_cons, List.length_append] at bound
  omega

theorem count_le (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    (a.tasks H E F).length ≤ capacity H a.j.M :=
  (item_count _).trans (a.items_length H E F bound)

theorem replies_length (E F : ℕ) (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    ((a.tasks H E F).flatMap Segments.Task.reply).length ≤
      capacity H a.j.M * Case.budget H a.j.M :=
  (a.tasks_reply_length H E F).trans (Nat.mul_le_mul_right _ (a.count_le H E F bound))

theorem returned_length (bound : (a.waiting H).length ≤ capacity H a.j.M) :
    (a.returned H).length + 1 ≤ response H a.j.M := by
  have hs := a.source_length H
  have hr := a.replies_length H 0 0 bound
  rw [tasks_reply] at hr
  rw [returned, List.length_append, Driver.frame_length, response, Nat.add_mul]
  omega

end GI.Quartic.Table.Lower.Round
