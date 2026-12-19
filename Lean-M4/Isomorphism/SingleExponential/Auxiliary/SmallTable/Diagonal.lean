import GIMachine.Auxiliary.SingleExponential.Components.Service
import GIMachine.First.Quartic.LabelScheme.Roster

/-!
# Tables over a group with no faithful letters

A faithful action on no letters forces a one-element group. Its only
element fixes every row, so a solution exists exactly when all diagonal
cells are present. The answer has no generators and the identity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful

theorem mem_interpret {G : Type} [Group G] [Subsingleton G] (a : Tables.Answer G) (g : G) :
    g ∈ (GeneratorCoset.interpret a).solutions ↔ a ≠ none := by
  cases a with
  | none => exact iff_of_false id (fun h => h rfl)
  | some b =>
    refine iff_of_true ?_ (Option.some_ne_none b)
    change g * b.rep⁻¹ ∈ listGroup b.generators
    rw [Subsingleton.elim (g * b.rep⁻¹) 1]
    exact Subgroup.one_mem _

namespace Problem

variable (q : Problem)

theorem subsingleton (h : q.s = 0) : Subsingleton q.G :=
  ⟨fun _ _ => q.faithful (Equiv.ext fun i => absurd i.isLt (by omega))⟩

/-- Every diagonal cell is present. -/
def Full : Prop := ∀ i : q.Index, q.t.cell i i ≠ none

open Classical in
/-- The answer when the identity is the only candidate. -/
def diagonal : Tables.Answer q.G := if q.Full then some ⟨[], 1⟩ else none

theorem diagonal_eq_none : q.diagonal = none ↔ ¬q.Full := by
  unfold diagonal
  split
  · exact iff_of_false (Option.some_ne_none _) (not_not_intro ‹_›)
  · exact iff_of_true rfl ‹_›

theorem diagonal_generators : Solvable.generators q.diagonal = [] := by
  unfold diagonal
  split <;> rfl

theorem diagonal_representative : Solvable.representative q.diagonal = 1 := by
  unfold diagonal
  split <;> rfl

theorem mem_solutions [Subsingleton q.G] (g : q.G) : g ∈ q.t.solutions ↔ q.Full := by
  have hg : ∀ i, q.t.action.act i g = i := fun i => by
    rw [Subsingleton.elim g 1, q.t.action.act_one]
  constructor
  · intro h i
    have hi := h i
    rw [hg i] at hi
    exact (mem_interpret (q.t.cell i i) g).mp hi
  · intro h i
    rw [hg i]
    exact (mem_interpret (q.t.cell i i) g).mpr (h i)

theorem diagonal_good (h : q.s = 0) : q.t.Good q.s q.diagonal := by
  have := q.subsingleton h
  refine ⟨?_, ?_⟩
  · ext g
    refine (mem_interpret q.diagonal g).trans (Iff.trans ?_ (q.mem_solutions g).symm)
    exact not_iff_comm.mp q.diagonal_eq_none.symm
  · intro b hb
    unfold diagonal at hb
    split at hb
    · cases hb
      exact Nat.zero_le _
    · cases hb

end Problem

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)
include h

theorem full : Num Γ (fun a => bit (q a).Full) := by
  let n := fun a => (q a).t.rows
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hc := h.cells inc (fun z => z.2) (fun z => z.2) (Num.finIndex Γ n) (Num.finIndex Γ n)
  have hb := bit_not (Solvable.absent (fun z : Σ a, Fin (n a) => (q z.1).u)
    (fun z => (q z.1).t.cell z.2 z.2) hc)
  exact First.Quartic.LabelScheme.bit_forall
    (q := fun a (i : Fin (n a)) => (q a).t.cell i i ≠ none) h.rows hb

theorem diagonal : Word Γ (fun a => Solvable.reply (q a).u (q a).diagonal) := by
  apply Solvable.assemble (fun a => (q a).u) (fun a => (q a).diagonal)
  · exact (bit_not h.full).congr fun a => congrArg bit (propext (q a).diagonal_eq_none.symm)
  · exact Word.congr (PermList.empty fun a => (q a).s) fun a => by
      dsimp only
      rw [(q a).diagonal_generators, List.map_nil]
  · exact Word.congr (Scan.Table.identity h.degree) fun a => by
      dsimp only
      rw [(q a).diagonal_representative, map_one]

end Visible

end GI.RAM.Auxiliary.SingleExponential.SmallTable
