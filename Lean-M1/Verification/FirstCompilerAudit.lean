import GIMachine.First.Compiler.Actual
import GIMachine.First.Layout

/-!
# An actual Schreier cell as a bit program

The result lists exactly the first projections of the stabilizer
generators, in the order emitted by the breadth-first algorithm.
The state at termination includes the original output suffix and
all original register values except the two explicit ports.
-/

namespace GI.Verification.FirstCompilerAudit

open GI.RAM GI.RAM.First GI.Faithful

theorem bit_cell (k : ℕ) :
    ∃ (P : Program) (A : ℕ), 0 < A ∧
    ∀ {p x : ℕ} (ps : List (Equiv.Perm (Fin p) × Equiv.Perm (Fin x))) (i j : Fin x),
      let ρ : RightAction (Equiv.Perm (Fin p) × Equiv.Perm (Fin x)) (Fin x) :=
        RightAction.ofPerm (MonoidHom.snd _ _)
      let rs := Sift.orbitReps ρ i ps
      let out := (rs.find? (fun g => decide (g.2⁻¹ i = j))).map fun g =>
        (⟨(Sift.stabilizerList ρ i ps).map Prod.fst,g.1⟩ : GeneratorCoset (Equiv.Perm (Fin p)))
      ∀ s : State,
        s.reg 9 = Window.numeral i.val ++ (Window.numeral j.val ++
          (Window.numeral p ++ (Window.numeral x ++ Request.packed ps))) →
        (∀ t, 3 ≤ t → t ≤ 12 → t ≠ 8 → t ≠ 9 → s.reg t = []) →
        (∀ t, 30+k ≤ t → s.reg t = []) →
        ∃ t, Halts ⟨[P],s⟩ t
          ((s.set 9 []).set 1 ((Payload.cosetCodec p).option.put out ++ s.reg 1)) ∧
          t ≤ A * (16+p+x+ps.length)^480 := by
  refine ⟨Compiler.actual k,Compiler.actualFee k,Compiler.actualFee_positive k,?_⟩
  intro p x ps i j ρ rs out s h hd hf
  obtain ⟨t,hr,ht⟩ := Compiler.actual_run k ps i j s h hd hf
  unfold volume at ht
  generalize he : (480 : ℕ) = e at ht ⊢
  exact ⟨t,hr.halts,ht⟩

theorem shift (slot k : ℕ) (P : Program) (u v : Bits) (b : ℕ)
    (run : ∀ s : State, (∀ i, i ≤ 29 → s.reg i = []) →
      (∀ i, 30+(k+30) ≤ i → s.reg i = []) →
      RunsTo P (s.set 0 u) (s.set 0 v) b)
    (s : State) (h : s.reg slot = u) (he : ∀ i, k ≤ i → s.reg i = []) (hs : slot < k) :
    ∃ t, Halts ⟨[relocate slot k P],s⟩ t (s.set slot v) ∧ t ≤ b := by
  obtain ⟨t,hr,ht⟩ := relocate_run slot k P u v b run s h he hs
  exact ⟨t,hr.halts,ht⟩

#print axioms GI.RAM.First.Compiler.input_wire
#print axioms GI.RAM.First.Compiler.io
#print axioms GI.RAM.First.Compiler.decode_run
#print axioms GI.RAM.First.Compiler.feed_run
#print axioms GI.RAM.First.Compiler.actual_run
#print axioms GI.RAM.First.relocate_run
#print axioms GI.Verification.FirstCompilerAudit.bit_cell
#print axioms GI.Verification.FirstCompilerAudit.shift

end GI.Verification.FirstCompilerAudit
