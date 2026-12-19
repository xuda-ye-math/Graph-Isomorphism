import Isomorphism.SingleExponential.Auxiliary.SmallTable.Packet
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Together
import GIMachine.First.Direct.Mask.Majority

/-!
# The small table service

On the orbit of a row the table is a labelled problem whose clusters
are the letters, each carrying one more copy than the degree. The
orbit programs are run for every row and their answers are conjoined.
No call leaves the machine, so the final word is read off directly.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables GI.Tables.Fixed
open GI.RAM.ShortRead
open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.TableRAM.Primitive.Labelled.Subsets (Place Permit RunsAt)
open GI.Auxiliary.SingleExponential.SmallTable
  (letterAction unitLayer copyPoints copyLayer shrunk rowMode copyPoints_pos copyPoints_kernel
    shrunk_small whole)

namespace Problem

variable (q : Problem) (hs : 0 < q.s)

/-- The restricted problem on the orbit of one row. -/
def rowProblem (j : q.Index) : Labelled.Problem where
  x := q.session
  hd := hs
  H := q.G
  S := Scope.self q.numbered
  n := (q.s + 1) * q.s
  m := q.s
  k := (Label.Orbit.roster (Scope.self q.numbered) q.t.action j).points.length
  u := 0
  ρ := copyPoints q.numbered
  σ := letterAction q.numbered
  τ := (Label.Orbit.roster (Scope.self q.numbered) q.t.action j).action
  P := copyLayer q.numbered
  i := Label.Orbit.first (Scope.self q.numbered) q.t.action j
  A := Finset.univ
  z := whole (d := q.s) (Label.Orbit.roster (Scope.self q.numbered) q.t.action j).action
    (Label.Orbit.first (Scope.self q.numbered) q.t.action j) (copyPoints_pos hs)
    (rowMode q.numbered)
    ((copyPoints_kernel q.numbered q.t.action).trans (Label.Orbit.kernel_roster q.t.action _))
  c := Label.Orbit.cells (Scope.self q.numbered) q.t.action (shrunk q.numbered q.t) j
  B := 2 ^ q.s * (2 ^ q.s * 2 ^ q.s)
  area := by
    rw [Label.allowance, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  small := fun _ _ => shrunk_small q.numbered q.t _ _

/-- The orbit programs of all rows. -/
abbrev calls : q.Index → (q.place hs).Cmd := fun j => (q.rowProblem hs j).worker

/-- Their conjunction in the numbered group. -/
abbrev joined : (q.place hs).Cmd := Abelian.Together.all (q.place hs) (q.calls hs)

/-- The charge of the row program records no request. -/
theorem joined_used : q.session.used (q.joined hs) = q.session.used (q.rowProgram hs) := rfl

theorem joined_run : (q.joined hs).run q.replies = q.rowAnswer hs := rfl

/-- The session never pauses for an answer. -/
theorem silent {A : Type} (D : q.session.Program A) : q.session.visible D = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

end Problem

variable {α : Type} {Γ : Formula.Context α}

/-- A play with an empty script leaves its result on the output. -/
theorem unplay {u : α → Bits} (h : Plays Γ (fun _ => []) u) : Word Γ u := by
  have out : Word Γ (fun i => report (u i) true []) :=
    h id (fun _ => Served.endOf []) (Word.const Γ [])
  exact (GI.RAM.Quartic.Aligned.Common.Fields.split (w := u) (tail := fun _ => [])
    ((out.drop (Num.const Γ 1)).congr (fun _ => rfl))).1

variable {q : α → Problem} (V : Visible Γ q) (hs : ∀ a, 0 < (q a).s)

include V

/-- The packet of the orbit of a visible row. -/
theorem Visible.part (j : ∀ a, (q a).Index) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => (sheet ((q a).place (hs a)) ((q a).rowProblem (hs a) (j a)).τ
      ((q a).rowProblem (hs a) (j a)).c).encode) :=
  sheet_slice (z := fun a => (q a).place (hs a)) (τ := fun a => (q a).t.action)
    (c := fun a => shrunk (q a).numbered (q a).t) (V.packet hs) j hj

theorem Visible.orbit (j : ∀ a, (q a).Index) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((q a).rowProblem (hs a) (j a)).k) :=
  sheet_rows (z := fun a => (q a).place (hs a))
    (τ := fun a => ((q a).rowProblem (hs a) (j a)).τ)
    (c := fun a => ((q a).rowProblem (hs a) (j a)).c) (V.part hs j hj)

theorem Visible.motion (j : ∀ a, (q a).Index) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Batch Γ (fun a => ((q a).rowProblem (hs a) (j a)).base.gens.map
      (((q a).rowProblem (hs a) (j a)).base.action.prod
        ((q a).rowProblem (hs a) (j a)).τ.toPerm)) :=
  sheet_motion (z := fun a => (q a).place (hs a))
    (τ := fun a => ((q a).rowProblem (hs a) (j a)).τ)
    (c := fun a => ((q a).rowProblem (hs a) (j a)).c) (V.part hs j hj)

omit V in
theorem Visible.all (V : Visible Γ q) (j : ∀ a, (q a).Index) :
    Word Γ (fun a => List.ofFn fun i => decide (i ∈ ((q a).rowProblem (hs a) (j a)).A)) :=
  First.Direct.Mask.bits (v := fun a => ((q a).rowProblem (hs a) (j a)).n)
    (p := fun a i => i ∈ ((q a).rowProblem (hs a) (j a)).A)
    ((V.degree.add (Num.const Γ 1)).mul V.degree)
    ((Num.const _ 1).congr (fun z => (bit_true (Finset.mem_univ z.2)).symm))

/-- The physical data of the orbit problem of a visible row. -/
theorem Visible.access (j : ∀ a, (q a).Index) (hj : Num Γ (fun a => (j a).val)) :
    Labelled.Interpreter.Access Γ (fun a => (q a).rowProblem (hs a) (j a)) where
  degree := V.degree
  size := V.degree
  n := (V.degree.add (Num.const Γ 1)).mul V.degree
  m := V.degree
  k := V.orbit hs j hj
  start := Num.const Γ 0
  mode := Num.const Γ 0
  width := Num.const Γ 0
  cap := V.budget.mul (V.budget.mul V.budget)
  parent := V.parents
  mask := V.all hs j
  points := V.points
  motion := V.motion hs j hj
  cell := fun e inc _ _ hx hy =>
    have part := (V.part hs j hj).pull e inc.port inc.value
    sheet_cell (z := fun b => (q (e b)).place (hs (e b)))
      (τ := fun b => ((q (e b)).rowProblem (hs (e b)) (j (e b))).τ)
      (c := fun b => ((q (e b)).rowProblem (hs (e b)) (j (e b))).c) part hx hy
  ambient := (V.home hs).ambient

/-- All orbit programs and their conjunction are executed. -/
theorem Visible.joined :
    RunsAt Γ (fun a => (q a).place (hs a)) (fun a => (q a).joined (hs a)) := by
  refine Abelian.together (V.home hs) V.rows (fun a => (q a).calls (hs a)) ?_ ?_
  · exact (V.port hs).restrict _ (fun _ _ hw => hw)
  · intro β Δ e inc j hj live
    exact Labelled.Clusters.solver _ ((V.weaken inc).access (fun b => hs (e b)) j hj) live

/-- The answer of the row program is a formula in the visible data. -/
theorem Visible.answer :
    Word Γ (fun a => Solvable.reply (q a).u ((q a).rowAnswer (hs a))) := by
  have runs := (V.joined hs).congr (r := fun _ => []) (fun a => (q a).silent _) (fun _ => rfl)
  exact (unplay runs).congr (fun a => rfl)

omit V

/-- The branch with at least one letter. -/
def positive : Positive where
  run q hs := q.rowAnswer hs
  good q hs := q.rowAnswer_good hs
  physical hs V := V.answer hs

/-- The small table service. -/
def solver : Solver := positive.solver

end GI.RAM.Auxiliary.SingleExponential.SmallTable
