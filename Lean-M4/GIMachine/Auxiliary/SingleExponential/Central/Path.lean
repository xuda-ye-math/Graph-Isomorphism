import GIMachine.Auxiliary.SingleExponential.Central.Join

/-!
# The bounded path of complement frames

At a trivial group the step freezes. At every other group the
integral mass strictly decreases. Only the degree is needed to bound
the number of steps, and each frame retains the same original input.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Node

variable (p : Node)

theorem terminal : (∀ i, p.v.act (p.s.get i) = 1) ↔ Subsingleton p.v.G := by
  refine ⟨fun h => ?_,fun h i => (congrArg p.v.act (h.elim _ 1)).trans (map_one _)⟩
  have ht : listGroup p.s ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,rfl⟩ := List.get_of_mem hg
    exact p.v.faithful ((h i).trans (map_one _).symm)
  rw [p.top] at ht
  have ho (x : p.v.G) : x = 1 := ht (Subgroup.mem_top x)
  exact ⟨fun x y => (ho x).trans (ho y).symm⟩

open scoped Classical in
def step : Node :=
  if h : Subsingleton p.v.G then p else
    (Branch.mk p (not_subsingleton_iff_nontrivial.mp h)).child

theorem step_unit (h : Subsingleton p.v.G) : p.step = p := dite_eq_left h

theorem step_branch (b : Branch) : b.p.step = b.child :=
  dite_eq_right (not_subsingleton_iff_nontrivial.mpr b.active)

theorem step_input : p.step.q = p.q := by
  unfold step
  split <;> rfl

theorem drops (h : ¬Subsingleton p.v.G) : p.step.rank < p.rank := by
  let b : Branch := ⟨p,not_subsingleton_iff_nontrivial.mp h⟩
  rw [step_branch b]
  exact b.drop

def path : ℕ → Node
  | 0 => p
  | n+1 => (path n).step

theorem path_input (n : ℕ) : (p.path n).q = p.q := by
  induction n with
  | zero => rfl
  | succ n ih => exact (p.path n).step_input.trans ih

theorem path_degree (n : ℕ) : (p.path n).v.n = p.v.n := by
  rw [(p.path n).degree,p.path_input,p.degree]

theorem progress (n : ℕ) :
    Subsingleton (p.path n).v.G ∨ (p.path n).rank + n ≤ p.rank := by
  induction n with
  | zero => exact .inr le_rfl
  | succ n ih =>
    rw [path]
    by_cases h : Subsingleton (p.path n).v.G
    · rw [(p.path n).step_unit h]
      exact .inl h
    right
    have := (p.path n).drops h
    have := ih.resolve_left h
    omega

abbrev depth := 256 * p.v.n

theorem end_path : Subsingleton (p.path p.depth).v.G := by
  by_contra h
  have hd := (p.path p.depth).drops h
  have he := (p.progress p.depth).resolve_left h
  have hb : p.rank ≤ p.depth := p.bound
  omega

abbrev wire := (Codec.permutation p.v.n).list.put p.points

abbrev frameRoom := Atom.Probe.space p.v.n (p.v.n^2)

theorem wire_length (n : ℕ) : (p.path n).wire.length ≤ p.frameRoom := by
  rw [frameRoom,← p.path_degree n]
  apply Atom.Probe.list_size
  rw [points,List.length_map]
  exact (p.path n).short

end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
