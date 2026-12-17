import Isomorphism.First.Caller.Stage.Program
import GIMachine.First.Scan.Program

/-!
# Checking layer execution and bounded image search

The execution check names the exact matrix block. The stated trace is
expanded as nested increasing-index traversals, including repeated cells.
The image checks include zero cap and two lifts with the same row action.
-/

namespace GI.Verification.FirstStageScan

open GI.RAM GI.Tables GI.Graph GI.Graph.FirstPlans.Frame

variable {deg k a d n m : ℕ} {r : Rates} {M : Orbits.Services r a}

theorem stage (C : Layers.Cell deg k M) (hd : 5 ≤ d) (w : Graph.Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (c : Cells w.baseGroup n) (hn : n ≤ (w.firstTable h hf).rows)
    (hp : ∀ i, (p.children i).action.Primitive) (hm : m < n) (ht : ρ.Transitive)
    (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c)
    (s : State) (hr : Orbits.Ready w h hf deg s)
    (h₀ : s.reg 0 = Layers.context (w.firstBase h hf) p c) :
    let R := w.firstBase h hf
    let D := p.advance R c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn hp (M d hd)
    let calls := (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j =>
      (p.resolve R i j c (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) hn (hp i)
        (M d hd)).requests f
    ∃ l, Block.Eval (Resolve.rawPort k w h hf f)
      (First.Stage.program deg First.Stage.extract C.code) s
      (s.set 0 (Layers.packet R σ (D.run f)).encode) l calls ∧
      l ≤ (Layers.stage C).A * (Layers.cost w h hf f D)^(Layers.stage C).b := by
  have run := (Layers.stage C).run d hd w h hf f hv p c hn hp hm ht hc hs s hr h₀
  rw [Layers.stage_program] at run
  have trace := Layers.Traversal.requests hd w h hf f p c hn hp M
  unfold Layers.Traversal.allPairs at trace
  rw [← trace] at run
  exact run

open GI.RAM.First.Scan

theorem zero (s q : ℕ) (gs : Columns s q) : state gs 0 0 = none := rfl

theorem no_generators (s q : ℕ) : state ([] : Columns s q) 1 1 = some [1] := by
  rfl

theorem duplicate {s q : ℕ} (r u : Pair s q) (h : r.2 = u.2) : prune [r,u] = [r] := by
  simp [prune,h]

theorem scan {G : Type} [Group G] {s q : ℕ} (ρ : RightAction G (Fin q))
    (v : G →* Faithful.Perm s) (gs : List G) (cap : ℕ) (u : State)
    (hl : First.low u) (hh : First.high k u) :
    ∃ c, Executes (routine.program k) (u.set 0 (input ρ v gs cap))
      (u.set 0 ((Packet.columnCodec s q).list.option.put
        ((Image.list ρ gs cap).map (List.map (v.prod ρ.toPerm))))) c ∧
      c ≤ routine.A k * (16+cap+s+q+gs.length)^routine.b :=
  routine.run k ρ v gs cap u hl hh

#print axioms stage
#print axioms zero
#print axioms no_generators
#print axioms duplicate
#print axioms scan
#print axioms GI.RAM.First.Stage.sweep_run
#print axioms GI.RAM.First.Stage.program_run
#print axioms GI.RAM.First.Stage.budget_bound
#print axioms GI.Graph.FirstPlans.Frame.Layers.stage_program
#print axioms GI.Graph.FirstPlans.Frame.Layers.Traversal.cost_le
#print axioms GI.RAM.First.Scan.search_eq
#print axioms GI.RAM.First.Scan.state_eq
#print axioms GI.RAM.First.Scan.state_bound
#print axioms GI.RAM.First.Scan.Batch.pruned
#print axioms GI.RAM.First.Scan.optional_result
#print axioms GI.RAM.First.Scan.program

end GI.Verification.FirstStageScan
