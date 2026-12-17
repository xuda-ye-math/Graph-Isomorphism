import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Registered

/-!
# Independent check of the first-table caller preamble

Expand the semantic target directly in terms of the original columns
and the two-colour string table. The bit execution must halt with no
change anywhere else in the state. The second check uses the complete
caller interface, including its ordered request trace.
-/

namespace GI.Verification.FirstCallerAudit

open GI.RAM GI.Graph GI.Tables GI.Graph.FirstPlans

theorem packet {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (slot k : ℕ) (hs : slot < k) (s : State)
    (hw : s.reg slot = w.encode) (he : ∀ i, k ≤ i → s.reg i = []) :
    let cols := ((Codec.permutation w.p).pair (Codec.permutation w.x)).list.put w.body.1
    let values := fun i j =>
      (stringEntry (w.firstBase h hf) w.rowAction w.body.2 w.body.2 i j).map
        (GeneratorCoset.project (w.firstBase h hf).action)
    let a := (GI.Faithful.Payload.cosetCodec w.p).option
    let target := Codec.nat.put w.p ++ (Codec.nat.put w.x ++
      (cols ++ ((a.vector w.x).vector w.x).put values))
    ∃ t, Halts ⟨[First.preamble slot k],s⟩ t (s.set slot target) ∧
      t ≤ First.coefficient k * (w.encode.length+2)^482 := by
  obtain ⟨t,e,le⟩ := First.preamble_run slot k hs w h hf s hw he
  rw [w.first_packet h hf] at e
  exact ⟨t,e.halts,le⟩

theorem caller {ctx inner : Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (B : Bank ctx) (c : TableCaller ctx inner T) :
    ∃ C : Caller ctx inner T, C.code = .seq (.basic (First.preamble ctx.slot B.start)) c.code ∧
      C.A = 1+First.coefficient B.start+c.A ∧ C.k = max 482 c.k :=
  ⟨TableCaller.prepend B c,rfl,rfl,rfl⟩

theorem wrapped {deg k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    (K : Frame.Kernel deg k T) (ht : ∀ d hd, (T d hd).Correct) :
    ∃ C : Caller (Frame.outer deg) (Alternative.Direct.inner k) T,
      C.code = .seq (.basic (First.preamble 0 (30+deg)))
        (.seq (.seq (.basic First.Header.save) (.seq K.code (.basic (transfer 29 0))))
          (.basic (First.Return.finalProgram 0 (30+deg)))) ∧
      C.k = max 482 (max 1680 (14*max K.b 1)) :=
  ⟨K.complete ht,rfl,rfl⟩

theorem registered (c : Faithful.Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Faithful.Ordinary.Exact.Registered c d hd
      (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {deg k A b : ℕ} (hd : 40 ≤ deg) {body : Block}
    (solve : Rooted.Solves (Rooted.channel deg hd) body A b)
    (K : Frame.Kernel deg k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced)) :
    UniformGI :=
  main_of_models_and_packets c r h ordinary correct priced hd solve K E

#print axioms GI.Graph.Payload.first_matrix_data
#print axioms GI.RAM.First.Actual.matrix_run
#print axioms GI.RAM.First.preamble_run
#print axioms packet
#print axioms caller
#print axioms wrapped
#print axioms Frame.Kernel.complete
#print axioms Frame.Kernel.public_program
#print axioms Frame.Kernel.uniform
#print axioms GI.packetProgram_bound
#print axioms GI.main_of_models_and_packets
#print axioms registered

end GI.Verification.FirstCallerAudit
