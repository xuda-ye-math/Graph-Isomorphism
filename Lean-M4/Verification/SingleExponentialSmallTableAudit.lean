import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver
import Lean.Util.CollectAxioms

/-!
# The small table service on its boundary cases

The service is run without letters, without rows, with a missing
diagonal cell, with every generator listed twice, and on a table whose
number of rows is unrelated to the number of letters. The machine
writes the word of the same ordered answer in every case.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialSmallTable

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Tables
open GI.RAM.Auxiliary.SingleExponential.SmallTable

section General

variable (q : Problem)

/-- The answer represents the whole solution set. -/
private theorem exact :
    (GeneratorCoset.interpret (solver.run q)).solutions = q.t.solutions := (solver.good q).1

/-- The answer is short in the number of faithful letters alone. -/
private theorem short (b : GeneratorCoset q.G) (h : solver.run q = some b) :
    b.generators.length ≤ q.s ^ 2 := (solver.good q).2 b h

/-- The machine writes the word of the ordered answer, in the faithful numbering. -/
private theorem word {α : Type} {Γ : Formula.Context α} {q : α → Problem} (V : Visible Γ q) :
    Word Γ (fun a => Solvable.reply (q a).u (solver.run (q a))) := solver.physical V

/-- Without letters the diagonal test decides. -/
private theorem zero (h : q.s = 0) : solver.run q = q.diagonal := positive.answer_zero q h

private theorem zero_full (h : q.s = 0) (full : ∀ i, q.t.cell i i ≠ none) :
    solver.run q = some ⟨[], 1⟩ := by
  rw [zero q h]
  unfold Problem.diagonal
  exact ite_eq_left full

private theorem zero_missing (h : q.s = 0) (i : q.Index) (hi : q.t.cell i i = none) :
    solver.run q = none :=
  (zero q h).trans (q.diagonal_eq_none.mpr fun full => full i hi)

/-- The empty row set succeeds. -/
private theorem zero_empty (h : q.s = 0) (hr : q.t.rows = 0) : solver.run q = some ⟨[], 1⟩ :=
  zero_full q h fun i => absurd i.isLt (by omega)

/-- Without rows every element is a solution, for any number of letters. -/
private theorem empty (hr : q.t.rows = 0) :
    (GeneratorCoset.interpret (solver.run q)).solutions = Set.univ := by
  rw [exact q]
  exact Set.eq_univ_of_forall fun g i => absurd i.isLt (by omega)

/-- The same problem with every generator listed twice. -/
private def twice : Problem where
  G := q.G
  s := q.s
  u := q.u
  faithful := q.faithful
  gens := q.gens ++ q.gens
  top := by rw [listGroup_append, sup_idem]; exact q.top
  t := q.t
  bound := q.bound

private theorem twice_exact :
    (GeneratorCoset.interpret (solver.run (twice q))).solutions = q.t.solutions :=
  exact (twice q)

/-- A single problem is visible in every context, also after an extension. -/
private theorem visible {α : Type} (Γ : Formula.Context α) : Visible Γ (fun _ => q) where
  degree := Num.const Γ q.s
  budget := Num.const Γ (2 ^ q.s)
  rows := Num.const Γ q.t.rows
  labels := Word.const Γ _
  action := Word.const Γ _
  cells := fun _ _ _ hi hj =>
    Restrict.select_word
      (t := fun _ => (⟨q.s, q.t.rows, [], fun i j =>
        (q.t.cell i j).map (GeneratorCoset.project q.u)⟩ : Tables.Packet))
      (Word.const _ _) hi hj

end General

section Tables

variable {G : Type} [Group G] {n : ℕ}

private theorem nil : listGroup ([] : List G) = ⊥ :=
  le_antisymm ((Subgroup.closure_le _).mpr fun _ h => by cases h) bot_le

/-- Identities on the diagonal and nothing else. -/
private def unitCell (G : Type) [Group G] (n : ℕ) : Fin n → Fin n → Answer G :=
  fun i j => if i = j then some ⟨[], 1⟩ else none

private theorem mem_unit (i j : Fin n) (g : G) :
    g ∈ entries (unitCell G n) i j ↔ i = j ∧ g = 1 := by
  change g ∈ (GeneratorCoset.interpret
    (if i = j then some (⟨[], 1⟩ : GeneratorCoset G) else none)).solutions ↔ _
  by_cases h : i = j
  · rw [ite_eq_left h]
    change g * 1⁻¹ ∈ listGroup [] ↔ _
    rw [inv_one, mul_one, nil, Subgroup.mem_bot]
    exact (and_iff_right h).symm
  · rw [ite_eq_right h]
    exact iff_of_false id fun e => h e.1

/-- The identity table for an arbitrary action on any number of rows. -/
private def unitTable (ρ : RightAction G (Fin n)) : Tables.Input G where
  rows := n
  action := ρ
  cell := unitCell G n
  compatible :=
    { moves := fun i j g h => by
        obtain ⟨rfl, rfl⟩ := (mem_unit i j g).mp h
        exact ρ.act_one i
      ternary := fun i i' j j' g h k hg hh hk => by
        obtain ⟨rfl, rfl⟩ := (mem_unit _ _ _).mp hg
        obtain ⟨rfl, rfl⟩ := (mem_unit _ _ _).mp hh
        obtain ⟨rfl, rfl⟩ := (mem_unit _ _ _).mp hk
        exact (mem_unit _ _ _).mpr ⟨rfl, by simp⟩ }

private theorem unit_solutions (ρ : RightAction G (Fin n)) (hn : 0 < n) :
    (unitTable ρ).solutions = {1} := by
  ext g
  constructor
  · intro hg
    exact ((mem_unit _ _ g).mp (hg ⟨0, hn⟩)).2
  · intro (h : g = 1) i
    subst h
    exact (mem_unit _ _ 1).mpr ⟨(ρ.act_one i).symm, rfl⟩

private theorem unit_bound (ρ : RightAction G (Fin n)) (s : ℕ) (i j : Fin n)
    (b : GeneratorCoset G) (h : (unitTable ρ).cell i j = some b) :
    b.generators.length ≤ (s + 1) ^ 2 := by
  change (if i = j then some (⟨[], 1⟩ : GeneratorCoset G) else none) = some b at h
  split at h
  · cases h
    exact Nat.zero_le _
  · cases h

/-- The action moving no row. -/
private def still (G : Type) [Group G] (n : ℕ) : RightAction G (Fin n) :=
  ⟨fun x _ => x, fun _ => rfl, fun _ _ _ => rfl⟩

/-- No cell at all. -/
private def voidTable (G : Type) [Group G] (n : ℕ) : Tables.Input G where
  rows := n
  action := still G n
  cell := fun _ _ => none
  compatible := ⟨fun _ _ _ h => False.elim h, fun _ _ _ _ _ _ _ h => False.elim h⟩

end Tables

/-- A problem without letters, on `n` rows, with no cell present. -/
private def point (n : ℕ) : Problem where
  G := Perm 0
  s := 0
  u := MonoidHom.id _
  faithful := Function.injective_id
  gens := []
  top := eq_top_iff.mpr fun g _ => by
    rw [show g = 1 from Equiv.ext fun i => absurd i.isLt (Nat.not_lt_zero _)]
    exact Subgroup.one_mem _
  t := voidTable (Perm 0) n
  bound := fun _ _ b h => absurd h (Option.some_ne_none b).symm

/-- No letters and no rows give the identity. -/
private theorem point_empty : solver.run (point 0) = some ⟨[], 1⟩ :=
  zero_empty (point 0) rfl rfl

/-- No letters and a missing diagonal cell give no answer. -/
private theorem point_missing (n : ℕ) : solver.run (point (n + 1)) = none :=
  zero_missing (point (n + 1)) rfl ⟨0, Nat.succ_pos n⟩ rfl

/-- The symmetric group on its letters, generated by all of its elements,
with the identity table on `n` rows that no element moves. -/
private def full (s n : ℕ) : Problem where
  G := Perm s
  s := s
  u := MonoidHom.id _
  faithful := Function.injective_id
  gens := Finset.univ.toList
  top := eq_top_iff.mpr fun g _ =>
    Subgroup.subset_closure (Finset.mem_toList.mpr (Finset.mem_univ g))
  t := unitTable (still (Perm s) n)
  bound := unit_bound (still (Perm s) n) s

/-- With letters but without rows the whole group is returned. -/
private theorem full_empty (s : ℕ) :
    (GeneratorCoset.interpret (solver.run (full s 0))).solutions = Set.univ :=
  empty (full s 0) rfl

/-- Repeated generators and any number of rows, however large against the letters. -/
private theorem full_twice (s n : ℕ) :
    (GeneratorCoset.interpret (solver.run (twice (full s (n + 1))))).solutions = {1} :=
  (twice_exact (full s (n + 1))).trans (unit_solutions _ (Nat.succ_pos n))

/-- The answer stays short when the rows outnumber the letters. -/
private theorem full_short (s : ℕ) (b : GeneratorCoset (Perm s))
    (h : solver.run (twice (full s (2 ^ 2 ^ s))) = some b) : b.generators.length ≤ s ^ 2 :=
  short (twice (full s (2 ^ 2 ^ s))) b h

/-- The word of that answer is written in every context. -/
private theorem full_word {α : Type} (Γ : Formula.Context α) (s n : ℕ) :
    Word Γ (fun _ => Solvable.reply (MonoidHom.id (Perm s))
      (solver.run (twice (full s n)))) :=
  word (visible (twice (full s n)) Γ)

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``solver, ``positive, ``Positive.solver, ``Visible.answer, ``Visible.joined,
      ``Visible.access, ``Visible.port, ``Visible.packet, ``Visible.diagonal,
      ``Problem.rowAnswer_good, ``Problem.diagonal_good, ``exact, ``short, ``word, ``empty,
      ``twice_exact, ``visible, ``point_empty, ``point_missing, ``full_empty, ``full_twice,
      ``full_short, ``full_word] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms solver
#print axioms full_twice
#print axioms full_word

end GI.Verification.SingleExponentialSmallTable
