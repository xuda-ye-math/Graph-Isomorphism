import GIMachine.First.Atom.Recursion.Concrete

/-!
# Checking the bounded recursion interface

The generic driver receives the request, rank and cap. The concrete
job adapter receives only the degree and the counted list of generators.
Both machines must preserve arbitrary destination suffixes, restore all
other registers and fit a uniform polynomial bound.
-/

namespace GI.Verification.FirstAtomRecursion

open GI.RAM GI.RAM.Formula GI.RAM.First.Atom.Recursion

variable {J : Type 1} (D : GI.RAM.First.Atom.Recursion.Driver J)

theorem early_stop (x : J) (i : ℕ) (h : D.rank x ≤ i) :
    D.go x (i+1) = D.go x i ∧ D.response (D.go x i) = [] := by
  have hr := D.rank_le x i
  have he : D.rank (D.go x i) = 0 := by omega
  exact ⟨D.stable _ he, D.terminal _ he⟩

theorem terminal_state (x : J) :
    D.frame x (D.rank x) = Codec.nat.put (D.rank x) := by
  rw [Driver.frame, D.bottom, List.append_nil]

theorem return_state (x : J) (i : ℕ) (h : D.rank x ≤ i) :
    D.frame x (D.rank x - i) = false :: D.response x := by
  rw [Nat.sub_eq_zero_of_le h]
  rfl

def ports {α : Type} (x : α → J) : Context α where
  Key := Fin 3
  val i a := if i = 0 then D.request (x a)
             else if i = 1 then ones (D.rank (x a))
             else ones (D.cap (x a))

theorem machine {α : Type} (x : α → J) :
    ∃ (p : Program) (A b : ℕ), ∀ (s : State) (a : α) (t : ℕ),
      s.reg 0 = D.request (x a) →
      s.reg 1 = ones (D.rank (x a)) →
      s.reg 2 = ones (D.cap (x a)) →
      D.rank (x a) ≤ t → D.cap (x a) ≤ t →
      (∀ j, 4 ≤ j → s.reg j = []) →
      RunsTo p s (s.set 3 (D.response (x a) ++ s.reg 3)) (A*(t+1)^b) := by
  let Γ := ports D x
  have hx : Word Γ (fun a => D.request (x a)) := Word.input Γ (0 : Fin 3)
  have hn : Num Γ (fun a => D.rank (x a)) := Word.input Γ (1 : Fin 3)
  have hc : Num Γ (fun a => D.cap (x a)) := Word.input Γ (2 : Fin 3)
  obtain ⟨p,A,b,h⟩ := (D.compute x hx hn hc).compile (fun i => i.val) 3 4
    (fun i => Nat.lt_succ_of_lt i.isLt) (by decide) (fun i => i.isLt.ne)
  refine ⟨p,A,b,?_⟩
  intro s a t h₀ h₁ h₂ hn' hc' free
  refine h s a t ?_ ?_ free
  · intro i
    change Fin 3 at i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro i
    change Fin 3 at i
    fin_cases i
    · exact (D.smallIn _).trans hc'
    · exact (ones_length _).le.trans hn'
    · exact (ones_length _).le.trans hc'

#print axioms Driver.cap_le
#print axioms Driver.rank_le
#print axioms Driver.bottom
#print axioms Driver.forward
#print axioms Driver.frame_bound
#print axioms Driver.read
#print axioms Driver.previous
#print axioms Driver.compute
#print axioms early_stop
#print axioms terminal_state
#print axioms return_state
#print axioms machine

namespace Concrete

open GI.RAM.First GI.RAM.First.Atom.Route

variable (route : ∀ j : Job, Port j.v.n j.s.length)
  (step : ∀ {α : Type} {Γ : Context α} (x : α → Job),
    Num Γ (fun a => (x a).v.n) →
    Image.PermList Γ (fun a => (x a).s.map (x a).v.act) →
    Relay Γ (fun a => (route (x a)).target) (fun a => response (some (x a))))

include step in
theorem stops (j : Job) (i : ℕ) (h : j.v.n < i) :
    (driver route step).go (some j) i = none := by
  have hr : rank ((driver route step).go (some j) i) ≤ j.v.n + 1 - i :=
    (driver route step).rank_le (some j) i
  rw [Nat.sub_eq_zero_of_le h] at hr
  cases he : (driver route step).go (some j) i with
  | none => rfl
  | some y =>
    rw [he, rank] at hr
    omega

noncomputable def inputs {α : Type} (x : α → Job) : Context α where
  Key := Fin 2
  val i a := if i = 0 then ones (x a).v.n else packed ((x a).s.map (x a).v.act)

include step in
theorem program {α : Type} (x : α → Job) :
    ∃ (p : Program) (A b : ℕ), ∀ (s : State) (a : α) (t : ℕ),
      s.reg 0 = ones (x a).v.n →
      s.reg 1 = packed ((x a).s.map (x a).v.act) →
      (x a).v.n ≤ t → (s.reg 1).length ≤ t →
      (∀ j, 3 ≤ j → s.reg j = []) →
      RunsTo p s (s.set 2 (response (some (x a)) ++ s.reg 2)) (A*(t+1)^b) := by
  let Γ := inputs x
  have hn : Num Γ (fun a => (x a).v.n) := Word.input Γ (0 : Fin 2)
  have hg : Image.PermList Γ (fun a => (x a).s.map (x a).v.act) := Word.input Γ (1 : Fin 2)
  have hw : Word Γ (fun a => response (some (x a))) :=
    GI.RAM.First.Atom.Route.machine route step (fun a => (x a).v)
      (fun a => (x a).s) (fun a => (x a).hs) hn hg
  obtain ⟨p,A,b,h⟩ := hw.compile (fun i => i.val) 2 3
    (fun i => Nat.lt_succ_of_lt i.isLt) (by decide) (fun i => i.isLt.ne)
  refine ⟨p,A,b,?_⟩
  intro s a t h₀ h₁ hn' hg' free
  refine h s a t ?_ ?_ free
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact (ones_length _).le.trans hn'
    · rw [h₁] at hg'
      exact hg'

#print axioms request_empty
#print axioms capacity_num
#print axioms advance_smaller
#print axioms dispatch
#print axioms driver
#print axioms GI.RAM.First.Atom.Route.machine
#print axioms stops
#print axioms program

end Concrete

end GI.Verification.FirstAtomRecursion
