import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Driver.Assembly
import Isomorphism.First.Driver.Buffer

/-!
# Audit of the compact intersection stack

The first check executes one descent and return over a nonempty suffix.
The remaining checks spell out the local charges, the uniform bit
bound and the graph theorem without postulating a recursive bit routine.
-/

namespace GI.Verification.DriverAudit

open GI.Faithful GI.RAM

namespace Example

def registers : RAM.Driver.Registers := ⟨0, 1, 2, by decide, by decide, by decide⟩

def body : RAM.Driver.Code where
  enter := .branch (.empty 0)
    (.seq (.op (.push 0 false)) (.op (.push 2 false)))
    (.seq (.op (.pop 0)) (.seq (.op (.push 1 false))
      (.seq (.op (.push 1 true)) (.op (.push 2 true)))))
  resume := .seq (.op (.pop 1)) (.op (.push 2 false))

def initial : State := ((State.initial [true]).set 1 [true,false,true]).set 7 [true]

def observe (fuel : ℕ) :=
  (RAM.run fuel ⟨[RAM.Driver.program registers body],initial⟩).map fun p =>
    (p.1,p.2.reg 0,p.2.reg 1,p.2.reg 2,p.2.reg 7)

theorem execution :
    observe 40 = none ∧ observe 41 = some (41,[false],[true,false,true],[],[true]) := by
  decide

def storageTest :=
  Program.seq (RAM.Driver.save 3 1 4)
    (.seq (.op (.pop 1)) (RAM.Driver.restore 3 1 4))

set_option maxRecDepth 4096 in
theorem storage :
    (RAM.run 118 ⟨[storageTest], initial.set 3 [false,true,false]⟩).map
      (fun p => (p.1,p.2.reg 1,p.2.reg 3,p.2.reg 4,p.2.reg 7)) =
      some (118,[true,false,true],[false,true,false],[],[true]) := by
  decide

end Example

open GI.Graph.FirstPlans

variable (M : Graph.Strategy) (inner : Graph.Interface)
    (R : RAM.Driver.Registers) (slot : R.slot = inner.slot)
    (mode : ∀ d s, inner.prepared d s → s.reg R.mode = [])
    (enter resume : Program) (A k : ℕ)
    (parts : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
        (f : ∀ y : (layout d).Child x, y.val.Reply),
      (∀ y : (layout d).Child x, y.val.Good (f y)) →
      let p := ((M.services d hd).passes.stage.driver.step x)
      ∃ n, RAM.Driver.Intervals R ⟨enter,resume⟩ (inner.prepared d) (wire d) x f p
          (.start x.payload.encode) n ∧
        n ≤ A * (x.degree + 2 + d + p.localCost f)^k)

include slot mode parts in
theorem compact_run (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (s : State) (hs : inner.prepared d s) (hi : s.reg inner.slot = x.payload.encode) :
    let y := (M.services d hd).solve x
    let c := M.params.price.calls
    ∃ steps, Executes (RAM.Driver.program R ⟨enter,resume⟩) s
        (s.set inner.slot (x.encodeReply y.answer)) steps ∧
      steps ≤ (A+11) * (x.degree + 2 + d + y.tree.cost)^(k+1+8*(c.param+c.size)) := by
  let K : Stack inner M.first.drivers := ⟨R,slot,⟨enter,resume⟩,mode,A,k,parts⟩
  exact K.execute (a := M.params.price.calls.param) (b := M.params.price.calls.size)
    (fun d hd => (M.services d hd).correct (M.serviceCorrect d hd))
    (fun d hd => (M.services d hd).branches hd (M.serviceCorrect d hd) (M.servicePrice d hd))
    d hd x s hs hi

theorem expanded (c : Ordinary.Rules) (r : Tables.Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {outer : Graph.Interface} (controller : Graph.Controller outer)
    (caller : Caller outer inner (frameTables r h))
    (K : Stack inner (registeredPlans c r h ordinary correct priced).drivers) :
    ∃ (program : Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ :=
    main_of_models_and_stack c r h ordinary correct priced controller caller K
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms Example.execution
#print axioms Example.storage
#print axioms GI.RAM.Driver.save_exec
#print axioms GI.RAM.Driver.restore_exec
#print axioms GI.RAM.Driver.register_length
#print axioms GI.RAM.Driver.RawLocal.compile
#print axioms GI.Graph.FirstPlans.Stack.ofRaw
#print axioms GI.RAM.Driver.frame_unique
#print axioms GI.RAM.Driver.Segment.local_run
#print axioms GI.RAM.Driver.Intervals.graft
#print axioms GI.RAM.Driver.Local.subtree
#print axioms GI.RAM.Driver.Local.run_nodes
#print axioms GI.RAM.Driver.Local.run
#print axioms GI.Graph.FirstPlans.Stack.execute
#print axioms GI.main_of_models_and_stack
#print axioms compact_run
#print axioms expanded

end GI.Verification.DriverAudit
