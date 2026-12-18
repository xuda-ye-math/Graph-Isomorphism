import GIMachine.Execution
import Lean.Util.CollectAxioms

/-!
# Finite control of the charged bit machine

The pending commands of a fixed program can be tabulated once. Every
choice of branch preserves the table, even when a loop runs forever.
The only data used to select the next control state is one test bit.
The trace lemma relates the number of transitions to the exact price
returned by the existing interpreter.
-/

namespace GI.Verification.ControlRAM

open RAM

/-- A sequence leaves its second command pending during the first.
A loop leaves a single copy of itself pending during its body. -/
def depth : Program → ℕ
  | .skip | .op _ => 1
  | .seq x y => max (depth x + 1) (depth y)
  | .branch _ x y => max (depth x) (depth y)
  | .loop _ b => depth b + 1

def level : List Program → ℕ
  | [] => 0
  | p :: k => max (depth p + k.length) (level k)

private theorem positive (p : Program) : 0 < depth p := by
  induction p <;> simp only [depth] <;> omega

theorem length_le (k : List Program) : k.length ≤ level k := by
  cases k with
  | nil => exact Nat.le_refl _
  | cons p k =>
    have := positive p
    simp only [List.length_cons, level]
    omega

/-- The preorder list can contain the same subprogram several times. -/
def code : Program → List Program
  | .skip => [.skip]
  | .op a => [.op a]
  | .seq x y => .seq x y :: (code x ++ code y)
  | .branch t x y => .branch t x y :: (code x ++ code y)
  | .loop t b => .loop t b :: code b

@[simp] private theorem self_mem (p : Program) : p ∈ code p := by cases p <;> simp [code]

private theorem nested {p q r : Program} (h : q ∈ code p) (u : r ∈ code q) :
    r ∈ code p := by
  induction p with
  | skip | op =>
    simp only [code, List.mem_singleton] at h
    subst q
    exact u
  | seq x y ihx ihy | branch _ x y ihx ihy =>
    simp only [code, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hx | hy
    · exact u
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihx hx))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihy hy))
  | loop _ b ih =>
    simp only [code, List.mem_cons] at h
    rcases h with rfl | hb
    · exact u
    · exact List.mem_cons_of_mem _ (ih hb)

def observe (p : Program) (s : State) : Bool :=
  match p with
  | .branch t _ _ | .loop t _ => t.eval s
  | _ => false

def dispatch : List Program → Bool → List Program
  | [], _ => []
  | .skip :: k, _ | .op _ :: k, _ => k
  | .seq x y :: k, _ => x :: y :: k
  | .branch _ x y :: k, b => (if b then x else y) :: k
  | .loop t body :: k, b => if b then body :: .loop t body :: k else k

/-- The original one-step semantics determines both the control successor
and the charge. An operation pays its own price and every other command
pays one unit. -/
theorem dispatch_step (p : Program) (k : List Program) (s : State) :
    (step p k s).2.todo = dispatch (p :: k) (observe p s) ∧
      (step p k s).1 = (match p with | .op a => a.cost s | _ => 1) := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem level_dispatch (k : List Program) (b : Bool) :
    level (dispatch k b) ≤ level k := by
  cases k with
  | nil => exact Nat.le_refl _
  | cons p k =>
    cases p <;> cases b <;> simp [dispatch, level, depth] <;> omega

private theorem code_dispatch {p : Program} {k : List Program}
    (h : ∀ q ∈ k, q ∈ code p) (b : Bool) :
    ∀ q ∈ dispatch k b, q ∈ code p := by
  cases k with
  | nil => exact h
  | cons q k =>
    obtain ⟨hq, hk⟩ := List.forall_mem_cons.mp h
    cases q with
    | skip | op => exact hk
    | seq x y =>
      simp only [dispatch, List.forall_mem_cons]
      exact ⟨nested hq (by simp [code]), nested hq (by simp [code]), hk⟩
    | branch _ x y =>
      cases b <;> simp only [dispatch, Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons]
        <;> exact ⟨nested hq (by simp [code]), hk⟩
    | loop _ body =>
      cases b
      · exact hk
      · simp only [dispatch, ↓reduceIte, List.forall_mem_cons]
        exact ⟨nested hq (by simp [code]), hq, hk⟩

/-- Each syntax occurrence has a fixed continuation within its enclosing
program, even when the occurrence is executed many times. -/
def frames : Program → List Program → List (List Program)
  | .skip, k => [.skip :: k]
  | .op a, k => [.op a :: k]
  | .seq x y, k => (.seq x y :: k) :: (frames x (y :: k) ++ frames y k)
  | .branch t x y, k => (.branch t x y :: k) :: (frames x k ++ frames y k)
  | .loop t body, k => (.loop t body :: k) :: frames body (.loop t body :: k)

@[simp] private theorem first (p : Program) (k : List Program) : p :: k ∈ frames p k := by
  cases p <;> simp [frames]

theorem frames_size (p : Program) (k : List Program) : (frames p k).length = (code p).length := by
  induction p generalizing k <;> simp_all [frames, code]

private theorem follows {p : Program} {k u : List Program} (h : u ∈ frames p k) (b : Bool) :
    dispatch u b ∈ frames p k ∨ dispatch u b = k := by
  induction p generalizing k with
  | skip | op =>
    simp only [frames, List.mem_singleton] at h
    subst u
    exact Or.inr rfl
  | seq x y ihx ihy =>
    simp only [frames, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hx | hy
    · simp [frames, dispatch]
    · rcases ihx hx with hf | hf <;> simp [frames, hf]
    · rcases ihy hy with hf | hf <;> simp [frames, hf]
  | branch _ x y ihx ihy =>
    simp only [frames, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hx | hy
    · cases b <;> simp [frames, dispatch]
    · rcases ihx hx with hf | hf <;> simp [frames, hf]
    · rcases ihy hy with hf | hf <;> simp [frames, hf]
  | loop _ body ih =>
    simp only [frames, List.mem_cons] at h
    rcases h with rfl | hx
    · cases b <;> simp [frames, dispatch]
    · rcases ih hx with hf | hf <;> simp [frames, hf]

/-- One entry per syntax occurrence, plus the halt state. -/
def table (p : Program) : List (List Program) := [] :: frames p []

theorem table_size (p : Program) : (table p).length = (code p).length + 1 := by
  simp [table, frames_size]

theorem entry (p : Program) : [p] ∈ table p := by
  simp [table]

/-- Both possible successors belong to the fixed table. -/
theorem closed {p : Program} {k : List Program} (h : k ∈ table p) (b : Bool) :
    dispatch k b ∈ table p := by
  simp only [table, List.mem_cons] at h ⊢
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact (follows h b).symm

/-- A prefix of the existing small-step execution, indexed by its number
of transitions and the sum of their charged costs. -/
inductive Prefix (start : Config) : Config → ℕ → ℕ → Prop
  | refl : Prefix start start 0 0
  | next {p : Program} {k : List Program} {s : State} {n c : ℕ}
      (pre : Prefix start ⟨p :: k, s⟩ n c) :
      Prefix start (step p k s).2 (n + 1) (c + (step p k s).1)

theorem prefix_bounds {p : Program} {s : State} {cfg : Config} {n c : ℕ}
    (h : Prefix ⟨[p], s⟩ cfg n c) :
    cfg.todo ∈ table p ∧ cfg.todo.length ≤ depth p ∧
      (∀ q ∈ cfg.todo, q ∈ code p) ∧ n ≤ c := by
  suffices t : cfg.todo ∈ table p ∧ level cfg.todo ≤ depth p ∧
      (∀ q ∈ cfg.todo, q ∈ code p) ∧ n ≤ c from
    ⟨t.1, Nat.le_trans (length_le _) t.2.1, t.2.2⟩
  induction h with
  | refl => exact ⟨entry p, by simp [level], by simp, Nat.le_refl _⟩
  | @next q k u n c _ ih =>
    rw [(dispatch_step q k u).1]
    exact ⟨closed ih.1 _, Nat.le_trans (level_dispatch _ _) ih.2.1,
      code_dispatch ih.2.2.1 _, Nat.add_le_add ih.2.2.2 (step_positive q k u)⟩

private theorem extend {start : Config} {t : State} (fuel : ℕ) {cfg : Config} {n z c : ℕ}
    (pre : Prefix start cfg n z) (h : RAM.run fuel cfg = some (c, t)) :
    ∃ m ≤ n + fuel, Prefix start ⟨[], t⟩ m (z + c) := by
  induction fuel generalizing cfg n z c with
  | zero =>
    rcases cfg with ⟨_ | ⟨p, k⟩, s⟩ <;> simp [RAM.run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, Nat.le_refl _, pre⟩
  | succ fuel ih =>
    rcases cfg with ⟨_ | ⟨p, k⟩, s⟩
    · simp [RAM.run] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n, Nat.le_add_right _ _, pre⟩
    · obtain ⟨d, next, eq⟩ : ∃ d next, step p k s = (d, next) := ⟨_, _, rfl⟩
      rw [RAM.run, eq] at h
      obtain ⟨⟨e, v⟩, run, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have pre' := pre.next
      rw [eq] at pre'
      obtain ⟨m, hm, hm'⟩ := ih pre' run
      refine ⟨m, by omega, ?_⟩
      change Prefix start ⟨[], v⟩ m (z + (d + e))
      rw [← Nat.add_assoc]
      exact hm'

/-- Every successful interpreter evaluation admits such a trace.
Its control count is bounded by both the fuel and the transition fee. -/
theorem run_trace {p : Program} {s t : State} {fuel c : ℕ}
    (h : RAM.run fuel ⟨[p], s⟩ = some (c, t)) :
    ∃ n, Prefix ⟨[p], s⟩ ⟨[], t⟩ n c ∧ n ≤ fuel ∧ n ≤ c := by
  have hx := extend fuel .refl h
  simp only [Nat.zero_add] at hx
  obtain ⟨n, hn, pre⟩ := hx
  exact ⟨n, pre, hn, (prefix_bounds pre).2.2.2⟩

private theorem collapse {start cfg : Config} {n z fuel c : ℕ} {t : State}
    (pre : Prefix start cfg n z) (h : RAM.run fuel cfg = some (c, t)) :
    RAM.run (n + fuel) start = some (z + c, t) := by
  induction pre generalizing fuel c with
  | refl => simpa using h
  | @next p k s n z _ ih =>
    have h' : RAM.run (fuel + 1) ⟨p :: k, s⟩ = some ((step p k s).1 + c, t) := by
      obtain ⟨fee, next, eq⟩ : ∃ fee next, step p k s = (fee, next) := ⟨_, _, rfl⟩
      rw [eq] at h
      rw [RAM.run, eq]
      change (RAM.run fuel next).map _ = _
      rw [h]
      rfl
    rw [Nat.add_assoc n, Nat.add_comm 1 fuel, Nat.add_assoc z]
    exact ih h'

/-- A terminating prefix with sufficient fuel gives exactly the same
result and cost as the interpreter, in both directions. -/
theorem run_iff {p : Program} {s t : State} {fuel c : ℕ} :
    RAM.run fuel ⟨[p], s⟩ = some (c, t) ↔
      ∃ n, Prefix ⟨[p], s⟩ ⟨[], t⟩ n c ∧ n ≤ fuel ∧ n ≤ c := by
  refine ⟨run_trace, ?_⟩
  rintro ⟨n, pre, hn, _⟩
  have h := collapse (fuel := fuel - n) (c := 0) (t := t) pre (by cases fuel - n <;> rfl)
  rwa [Nat.add_sub_of_le hn, Nat.add_zero] at h

open Lean

run_cmd do
  for target in [`GI.Verification.ControlRAM.dispatch_step,
      `GI.Verification.ControlRAM.table_size, `GI.Verification.ControlRAM.closed,
      `GI.Verification.ControlRAM.prefix_bounds, `GI.Verification.ControlRAM.run_iff,
      `GI.Verification.ControlRAM.run_trace] do
    for ax in ← collectAxioms target do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"

#print axioms prefix_bounds
#print axioms run_iff

end GI.Verification.ControlRAM
