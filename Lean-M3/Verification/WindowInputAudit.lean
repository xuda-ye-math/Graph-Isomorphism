import GIMachine.WindowInput.Convert

/-!
# Independent check of the packet encoder

The statement gives the raw degree, generator, shift and colour layout,
the external procedure value, and the exact changed registers. The
runtime assertion starts with a singleton instruction queue.
-/

namespace GI.Verification.WindowInputAudit

open GI.RAM GI.RAM.Stacks GI.Faithful.Window GraphIso GraphIso.TM

theorem packet (q : Task) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put q.n ++ ((Codec.permutation q.n).list.put q.gens ++
      ((Codec.permutation q.n).put q.shift ++ (List.ofFn q.mark ++ w))))
    (hd : ∀ i, 2 ≤ i → i ≤ 17 → s.reg i = []) :
    let colours := Array.ofFn fun i => (q.mark i).toNat
    let input : Closed.inputType.denote :=
      ((colours,colours),WinData.ofPoints q.n (List.range q.n),
        PermData.ofPerm q.shift,q.n,q.gens.map PermData.ofPerm)
    ∃ t, Halts ⟨[WindowInput.convert],s⟩ t
      ((s.set 0 w).set 1 (Compiler.alphabet.pack (ser Closed.inputType input) ++ s.reg 1)) ∧
      t ≤ 1520*(q.n+1)^4*(q.gens.length+1) := by
  have hi : s.reg 0 = q.encode ++ w := by
    rw [WindowInput.local_eq,WindowInput.localBits]
    simpa only [List.append_assoc] using h
  obtain ⟨t,e,le⟩ := WindowInput.convert_cost q w s hi hd
  exact ⟨t,e.halts,le⟩

#print axioms GI.RAM.RunsTo.rename
#print axioms GI.RAM.WindowInput.lookupInverse_spec
#print axioms GI.RAM.WindowInput.assemble
#print axioms GI.RAM.WindowInput.convert_run
#print axioms packet

end GI.Verification.WindowInputAudit
