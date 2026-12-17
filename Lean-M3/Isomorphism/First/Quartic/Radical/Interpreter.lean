import Isomorphism.First.Quartic.Radical.Envelope
import Isomorphism.First.Quartic.Radical.Semantic
import Isomorphism.First.Quartic.LabelStack.Problem

/-!
# Instantiating the rectangular interpreter at the root scheme

A transitive row problem supplies the same list of representatives on
each side. The listed layer and the common allowance certify all fields
of the interpreter's public input.
-/

noncomputable section

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM GI.RAM.First.Quartic GI.Tables

namespace Call

variable {r : Rates} (v : Call r)

abbrev σ := (Layers.Quartic.marks r v.j.hd v.j.x).parents.comap v.j.proj.project

def problem (hn : LabelScheme.Native v.P v.plan) : Problem where
  D := v.D
  W := v.W
  n := v.n
  m := v.m
  ρ := v.ρ
  σ := v.σ
  P := v.P
  M := v.τ.stabilizer v.start
  K := ⊤
  scheme := v.plan
  I := Fin v.k
  J := Fin v.k
  L := v.side
  B := v.side
  c := v.c
  a := v.n
  b := Label.allowance v.m v.U
  native := hn
  listed := v.listed
  bounded := v.bounded
  fits := v.fits
  ha := v.points
  hb := v.expansion
  hl := v.volume
  hr := v.volume
  small := v.small_grid

variable (hn : LabelScheme.Native v.P v.plan)

theorem problem_input : (v.problem hn).input = v.envelope := by
  simp only [problem,Problem.input,Problem.header,envelope,profile,header,D,R]
  rfl

theorem problem_output : (v.problem hn).output = v.output := by
  refine Eq.trans ?_ v.output_eq
  simp only [problem,Problem.output,Problem.task,body,D,B]
  rfl

theorem problem_log : (v.problem hn).log = v.log := by
  refine Eq.trans ?_ v.log_eq
  simp only [problem,Problem.log,Problem.task,body,D,B]
  rfl

end Call

theorem interpreter {r : Rates} (hn : ∀ v : Call r, LabelScheme.Native v.P v.plan)
    (h : Problem.Executes) : Interpreter r := by
  have step := Active.Run.pull h (fun v : Call r => v.problem (hn v))
  exact step.congr (fun v => v.problem_input (hn v)) (fun v => v.problem_output (hn v))
    (fun v => v.problem_log (hn v))

end GI.Quartic.Table.Transitive
