import Isomorphism.First.Quartic.Radical.Interpreter
import GIMachine.First.Quartic.LabelScheme.Source

/-!
# Feeding the transitive scheme into the listed compiler

The universal compiler receives the full active point set, the policy
of the quartic marking, and the two actual side lists. Its output is
the exact profile consumed by the interpreter.
-/

noncomputable section

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM GI.RAM.First.Quartic GI.Tables
open GI.RAM.First.Quartic.LabelScheme (Source Native)

namespace Call

variable {r : Rates} (v : Call r)

private theorem listed_bound {H : Type} [Group H] {n m u : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} {P : Layer ρ σ}
    (p : Label.Policy P u)
    (h : match p with | .listed _ => True | .natural _ => False) :
    ∀ j, Nat.card (P.children j).action.toPerm.range ≤ 2 ^ u := by
  cases p with
  | listed h' => exact h'
  | natural _ => exact False.elim h

def source : Source where
  G := v.j.w.baseGroup
  H := v.j.x.acting
  I := Fin v.k
  J := Fin v.k
  s := v.j.w.p
  d := v.j.d
  n := v.n
  m := v.m
  u := v.U
  W := v.W
  R := v.j.extended
  S := v.j.scope
  ρ := v.ρ
  σ := v.σ
  P := v.P
  M := v.τ.stabilizer v.start
  K := ⊤
  T := ⊤
  z := v.z
  r := v.rate
  t := v.j.t
  L := v.side
  B := v.side
  ho := listed_bound v.mode trivial
  ha := Label.Orbit.active v.hn
  clusters := v.clusters
  tuples := v.local_order

theorem source_input : v.source.input = v.request := by
  simp only [Source.input,source,request,R]
  rfl

theorem source_plan : v.source.plan = v.plan := by
  simp only [Source.plan,Source.mode,source,plan,built,mode,Fixed.Quartic.Labels.policy]
  rfl

theorem source_output : v.source.output = v.profile := by
  rw [Source.output,v.source_plan]
  simp only [source,profile,R]
  rfl

theorem source_native : Native v.source.P v.source.plan = Native v.P v.plan := by
  rw [v.source_plan]
  simp only [source]
  rfl

end Call

theorem profiles {r : Rates} (h : First.Labels.Transform Source.input Source.output) :
    Profiles r := by
  intro α Γ e he
  have g := h (fun i => (e i).source) (he.congr (fun i => (e i).source_input.symm))
  exact g.congr (fun i => (e i).source_output)

theorem native {r : Rates} (h : ∀ z : Source, Native z.P z.plan) (v : Call r) :
    Native v.P v.plan :=
  Eq.mp v.source_native (h v.source)

theorem uniform (r : Rates)
    (hp : First.Labels.Transform Source.input Source.output)
    (hn : ∀ z : Source, Native z.P z.plan) (hi : Problem.Executes) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Quartic.headerSpec r)) :=
  single (profiles hp) (interpreter (native hn) hi)

end GI.Quartic.Table.Transitive
