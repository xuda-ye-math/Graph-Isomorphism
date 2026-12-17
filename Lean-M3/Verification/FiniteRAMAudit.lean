import GIMachine.Execution
import Lean.Util.CollectAxioms

/-!
# Finite histories for bit RAM execution

The second evaluator has no register file or memory given by a function.
It records stack edits and bit writes on two finite lists. A register is
reconstructed by replaying its edits, and a read uses the latest write to
the address, defaulting to zero. Each list grows only at the front.
-/

namespace GI.Verification.FiniteRAM

open RAM

structure Journal where
  input : Bits
  edits : List (ℕ × Option Bool)
  writes : List (Bits × Bool)

def read (w : Bits) (i : ℕ) : List (ℕ × Option Bool) → Bits
  | [] => if i = 0 then w else []
  | (j, b) :: xs =>
    let rest := read w i xs
    if i = j then match b with
      | some v => v :: rest
      | none => rest.tail
    else rest

def lookup (a : Bits) : List (Bits × Bool) → Bool
  | [] => false
  | (b, x) :: xs => if a = b then x else lookup a xs

def Journal.reg (s : Journal) (i : ℕ) := read s.input i s.edits

def Journal.state (s : Journal) : State :=
  ⟨s.reg, fun a => lookup a s.writes⟩

def check (s : Journal) : Test → Bool
  | .empty i => (s.reg i).isEmpty
  | .nonempty i => !(s.reg i).isEmpty
  | .top i => (s.reg i).headD false

def act (s : Journal) : Op → Journal
  | .push i b => {s with edits := (i, some b) :: s.edits}
  | .pop i => {s with edits := (i, none) :: s.edits}
  | .load a i => {s with edits := (i, some (lookup (s.reg a) s.writes)) :: s.edits}
  | .store a i => {s with writes := (s.reg a, (s.reg i).headD false) :: s.writes}

def charge (s : Journal) : Op → ℕ
  | .push .. | .pop .. => 1
  | .load a _ | .store a _ => (s.reg a).length + 2

def advance (p : Program) (k : List Program) (s : Journal) : ℕ × List Program × Journal :=
  match p with
  | .skip => (1, k, s)
  | .op a => (charge s a, k, act s a)
  | .seq x y => (1, x :: y :: k, s)
  | .branch t y n => (1, (if check s t then y else n) :: k, s)
  | .loop t b => (1, if check s t then b :: .loop t b :: k else k, s)

def replay : ℕ → List Program → Journal → Option (ℕ × Journal)
  | _, [], s => some (0, s)
  | 0, _ :: _, _ => none
  | fuel + 1, p :: k, s =>
    let (c, next, u) := advance p k s
    (replay fuel next u).map fun r => (c + r.1, r.2)

private theorem step_eq (p : Program) (k : List Program) (s : Journal) :
    RAM.step p k s.state =
      let (c, next, u) := advance p k s
      (c, ⟨next, u.state⟩) := by
  cases p with
  | op a =>
    cases a <;> simp [RAM.step, Op.apply, Op.cost, State.set, Journal.state, Journal.reg,
      advance, charge, act, read, lookup, funext_iff] <;> grind
  | branch t _ _ | loop t _ => cases t <;> rfl
  | _ => rfl

theorem replay_eq (fuel : ℕ) (k : List Program) (s : Journal) :
    RAM.run fuel ⟨k, s.state⟩ =
      (replay fuel k s).map (fun r => (r.1, r.2.state)) := by
  induction fuel generalizing k s with
  | zero => cases k <;> rfl
  | succ fuel ih =>
    cases k with
    | nil => rfl
    | cons p k =>
      rw [RAM.run, replay, step_eq]
      obtain ⟨c, next, u, h⟩ : ∃ c next u, advance p k s = (c, next, u) :=
        ⟨_, _, _, rfl⟩
      simp only [h, ih, Option.map_map]
      rfl

/-- A stack edit uses a unary register number with its delimiter and
two tag bits. A write uses a unary address length with its delimiter,
the address itself and its data bit. The input is on a separate tape. -/
def Journal.volume (s : Journal) : ℕ :=
  s.input.length + (s.edits.map fun x => x.1 + 3).sum +
    (s.writes.map fun x => 2 * x.1.length + 2).sum

/-- Every program has a fixed upper bound on the size of an edit. -/
def width : Program → ℕ
  | .op (.push i _) | .op (.pop i) | .op (.load _ i) => i + 3
  | .seq x y | .branch _ x y => max (width x) (width y)
  | .loop _ b => width b
  | _ => 2

private def Fits (B : ℕ) (k : List Program) := ∀ p ∈ k, width p ≤ B

private theorem advance_bound (B : ℕ) (hb : 2 ≤ B) (p : Program) (k : List Program) (s : Journal)
    (fit : Fits B (p :: k)) :
    let (c, next, u) := advance p k s
    Fits B next ∧ u.volume ≤ s.volume + B * c := by
  simp only [Fits, List.forall_mem_cons] at fit
  obtain ⟨hp, hk⟩ := fit
  cases p with
  | op a =>
    refine ⟨hk, ?_⟩
    have hfee := Nat.mul_le_mul_right (charge s a) hb
    have hbase : B ≤ B * charge s a :=
      Nat.le_mul_of_pos_right B (by cases a <;> simp [charge])
    cases a <;> simp only [width, charge, act, Journal.volume, List.map_cons,
      List.sum_cons] at hp hfee hbase ⊢ <;> omega
  | skip => exact ⟨hk, Nat.le_add_right _ _⟩
  | seq x y =>
    simp only [advance, Fits, width, List.forall_mem_cons] at hp ⊢
    exact ⟨⟨by omega, by omega, hk⟩, by omega⟩
  | branch t x y =>
    simp only [advance, Fits, width, List.forall_mem_cons] at hp ⊢
    split <;> exact ⟨⟨by omega, hk⟩, by omega⟩
  | loop t b =>
    simp only [advance]
    split
    · simp only [Fits, List.forall_mem_cons, width] at hp ⊢
      exact ⟨⟨hp, hp, hk⟩, by omega⟩
    · exact ⟨hk, by omega⟩

private theorem replay_bound (B : ℕ) (hb : 2 ≤ B) (fuel : ℕ) (k : List Program) (s : Journal)
    (fit : Fits B k) (c : ℕ) (t : Journal) (h : replay fuel k s = some (c, t)) :
    t.volume ≤ s.volume + B * c := by
  induction fuel generalizing k s c with
  | zero =>
    cases k <;> simp [replay] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ fuel ih =>
    cases k with
    | nil =>
      simp [replay] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | cons p k =>
      have ha := advance_bound B hb p k s fit
      obtain ⟨price, next, u, eq⟩ : ∃ price next u, advance p k s = (price, next, u) :=
        ⟨_, _, _, rfl⟩
      rw [replay, eq] at h
      rw [eq] at ha
      obtain ⟨fit', hstep⟩ := ha
      obtain ⟨⟨d, v⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hrec := ih next u fit' d hr
      change v.volume ≤ s.volume + B * (price + d)
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact Nat.le_trans hrec (Nat.add_le_add_right hstep _)

/-- The journal interpreter returns exactly the same cost and state.
The entire accumulated history is linear in the charged bit cost for
each fixed program, including repeated accesses to the same location. -/
theorem finite_run (p : Program) (w : Bits) (fuel c : ℕ) (t : State) :
    RAM.run fuel ⟨[p], State.initial w⟩ = some (c, t) ↔
      ∃ j : Journal, replay fuel [p] ⟨w, [], []⟩ = some (c, j) ∧ j.state = t ∧
        j.volume ≤ w.length + max 2 (width p) * c := by
  change RAM.run fuel ⟨[p], (Journal.mk w [] []).state⟩ = _ ↔ _
  rw [replay_eq]
  constructor
  · intro h
    obtain ⟨⟨d, j⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨j, hr, rfl, ?_⟩
    exact replay_bound _ (Nat.le_max_left 2 (width p)) fuel [p] ⟨w, [], []⟩
      (by simp [Fits, Nat.le_max_right]) d j hr
  · rintro ⟨j, hr, rfl, _⟩
    rw [hr]
    rfl

open Lean

run_cmd do
  for target in [`GI.Verification.FiniteRAM.replay_eq, `GI.Verification.FiniteRAM.finite_run] do
    for ax in ← collectAxioms target do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"

#print axioms replay_eq
#print axioms finite_run

end GI.Verification.FiniteRAM
