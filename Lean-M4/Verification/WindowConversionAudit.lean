import GIMachine.Window.Visible
import GIMachine.Window.Compact.Packet

/-!
# Checks for the window solver's output conversion

The first statement uses arbitrary suffixes on both stacks. The second
combines the closed computation with the converter, spells out its
price and tests the meaning of every element of the returned coset.
-/

namespace GI.Verification.WindowConversionAudit

open GI.Faithful GI.Faithful.Window GI.RAM

theorem reads_answer (q : Task) (s : State) (w : Bits)
    (h : s.reg 0 = Stacks.Compiler.alphabet.pack (Closed.answer q) ++ w)
    (clean : ∀ i, 2 ≤ i → i ≤ 8 → s.reg i = []) :
    RunsTo Window.readReply s
      ((s.set 0 w).set 1 ((Payload.cosetCodec q.n).option.put (Bridge.algorithm.run q).1 ++
        s.reg 1)) (1200*(q.n+1)^5) := by
  apply Window.convert_output q s w h
  exact ⟨⟨⟨⟨clean 2 (by decide) (by decide),clean 3 (by decide) (by decide),
    clean 4 (by decide) (by decide)⟩,clean 5 (by decide) (by decide)⟩,
    clean 6 (by decide) (by decide)⟩,clean 7 (by decide) (by decide),
    clean 8 (by decide) (by decide)⟩

theorem runs_decoded : ∃ c : ℕ, ∀ k : ℕ, ∃ (p : Program) (A : ℕ), 0 < A ∧
    ∀ q : Task, ∃ r : Option (GeneratorCoset (Equiv.Perm (Fin q.n))),
      (∀ g, g⁻¹ ∈ (GeneratorCoset.interpret r).solutions ↔
        q.shift⁻¹ * g ∈ Subgroup.closure {h | h ∈ q.gens} ∧
          ∀ i, q.mark i = q.mark (g i)) ∧
      (∀ z, r = some z → z.generators.length ≤ 2*q.n*(2*q.n)) ∧
      ∀ s : State, (∀ i, i ≤ 24 ∨ 25+k ≤ i → s.reg i = []) →
        RunsTo p (s.set 1 (Stacks.Compiler.alphabet.pack (Closed.encode q)))
          (s.set 1 ((Payload.cosetCodec q.n).option.put r))
          (A * (2*(100*(q.n+1)^6 + 60*q.gens.length*(q.n+1)^2 +
            2^(c*(Nat.log 2 q.n+1)^8)))^120) := by
  obtain ⟨c,hc⟩ := Bridge.priced
  exact ⟨c,fun k => ⟨Window.decoded k,Window.factor (Window.ports k)+1201,by omega,
    fun q => ⟨(Bridge.algorithm.run q).1,(Bridge.correct q).1,(Bridge.correct q).2,
      fun _ h => Window.decoded_run q k c hc h⟩⟩⟩

#print axioms GI.RAM.Window.convert_reply
#print axioms GI.RAM.Window.convert_output
#print axioms GI.Verification.WindowConversionAudit.reads_answer
#print axioms GI.Verification.WindowConversionAudit.runs_decoded

end GI.Verification.WindowConversionAudit

namespace GI.Verification.WindowConversionAudit

open GI.Faithful GI.Faithful.Window GI.RAM

theorem local_packets :
    ∃ (p : Program) (C c : ℕ), 0 < C ∧ ∀ q : Task,
      ∃ r : Option (GeneratorCoset (Equiv.Perm (Fin q.n))),
        (∀ g, g⁻¹ ∈ (GeneratorCoset.interpret r).solutions ↔
          q.shift⁻¹ * g ∈ Subgroup.closure {h | h ∈ q.gens} ∧
          ∀ i, q.mark i = q.mark (g i)) ∧
        (∀ z, r = some z → z.generators.length ≤ 2*q.n*(2*q.n)) ∧
        RunsIn p (Codec.nat.put q.n ++
          ((Codec.permutation q.n).list.put q.gens ++ (Codec.permutation q.n).put q.shift) ++
            List.ofFn q.mark)
          ((Payload.cosetCodec q.n).option.put r)
          (C * (2*(100*(q.n+1)^6 + 60*q.gens.length*(q.n+1)^2 +
            2^(c*(Nat.log 2 q.n+1)^8)))^120) := by
  obtain ⟨p,C,c,hC,h⟩ := Window.packets
  refine ⟨p,C,c,hC,fun q => ?_⟩
  obtain ⟨r,hr,hex⟩ := h q
  exact ⟨r,hr.1,hr.2,hex⟩

#print axioms GI.RAM.Window.service_actual
#print axioms GI.RAM.Window.packets
#print axioms GI.RAM.Window.project_exact
#print axioms GI.Verification.WindowConversionAudit.local_packets

end GI.Verification.WindowConversionAudit

namespace GI.Verification.WindowConversionAudit

open GI.Faithful GI.Faithful.Window GI.RAM

theorem compresses (k n : ℕ) (a : GeneratorCoset (Equiv.Perm (Fin n))) (s : State)
    (hs : ∀ i, i ≤ 24 ∨ 25+k ≤ i → s.reg i = []) :
    ∃ ys : List (Equiv.Perm (Fin n)), listGroup ys = listGroup a.generators ∧
      ys.length ≤ n*n ∧ ys.Sublist a.generators ∧
      RunsTo (Window.Compact.program k)
        ((s.set 0 ((Payload.cosetCodec n).option.put (some a))).set 7 (ones n))
        (s.set 1 ((Payload.cosetCodec n).option.put (some ⟨ys,a.rep⟩)))
        (Window.Compact.coefficient k * (300*(n+1)^6*(a.generators.length+1)^2)^120) :=
  ⟨compressGenerators a.generators,listGroup_compressGenerators _,
    Window.Compact.short_count _,compressWith_sublist groupMember _,
    Window.Compact.run_some _ _ hs⟩

theorem restores (k e d : ℕ) (x : Input d) (s : State)
    (hs : ∀ i, i ≤ 25 ∨ 26+k ≤ i → s.reg i = []) :
    let a := GI.Faithful.Window.apply Bridge.algorithm e x
    (GeneratorCoset.interpret a.1).solutions = x.left.solutions ∩ x.right.solutions ∧
      (∀ z, a.1 = some z → z.generators.length ≤ x.degree^2) ∧
      RunsTo (Window.resolve k)
        ((s.set 1 (task x).encode).set 25 (ones x.degree))
        (s.set 0 (x.encodeReply a.1)) (Window.resolveFactor k * a.2^120) := by
  have hc := GI.Faithful.Window.correct Bridge.algorithm e x Bridge.correct
  exact ⟨hc.1,hc.2,Window.resolve_run x e ⟨fun i hi => hs i (by omega),
    hs 25 (.inl (by decide))⟩⟩

#print axioms GI.RAM.Window.Compact.runs_entry
#print axioms GI.RAM.Window.Compact.run_reply
#print axioms GI.Verification.WindowConversionAudit.compresses
#print axioms GI.Verification.WindowConversionAudit.restores

end GI.Verification.WindowConversionAudit

namespace GI.Verification.WindowConversionAudit

open GI.Faithful GI.Faithful.Window GI.RAM

theorem in_place (k : ℕ) :
    ∃ (p : Program) (C : ℕ), ∀ e d (x : Input d) (s : State),
      s.reg 0 = x.payload.encode →
      (∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+k ≤ i → s.reg i = []) →
      let a := GI.Faithful.Window.apply Bridge.algorithm e x
      ∃ t, Halts ⟨[p],s⟩ t (s.set 0 (x.encodeReply a.1)) ∧ t ≤ C * a.2^120 := by
  refine ⟨Window.directProgram k,Window.directFactor k,fun e _ x s h hs => ?_⟩
  obtain ⟨t,ht,hb⟩ := Window.direct_run k e x s h hs
  exact ⟨t,ht.halts,hb⟩

theorem direct :
    ∃ (p : Program) (C : ℕ) (E : ℕ → ℕ), 0 < C ∧ ∀ k d (x : Input d),
      5 ≤ d → x.degree ≤ (2^((Nat.clog 2 (d+2))^2))^(k+1) →
      ∃ r : Option (GeneratorCoset (Equiv.Perm (Fin x.degree))),
        (∀ g, g ∈ (GeneratorCoset.interpret r).solutions ↔
          g ∈ x.payload.data.2.2.1.solutions ∧ g ∈ x.payload.data.2.2.2.solutions) ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn p x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (C * (2^d)^(E k)) := by
  obtain ⟨p,C,c,hC,hr⟩ := Window.direct_visible
  refine ⟨p,C,fun k => GI.Faithful.Window.exponent k c 0 * 120,hC,fun k d x hd hx => ?_⟩
  obtain ⟨r,ha,hb,hu⟩ := hr k d x hd hx
  exact ⟨r,fun g => by rw [ha]; rfl,hb,hu⟩

#print axioms GI.RAM.Window.Compact.external_run
#print axioms GI.RAM.Window.direct_run
#print axioms GI.RAM.Window.direct_exact
#print axioms GI.RAM.Window.direct_visible
#print axioms GI.Verification.WindowConversionAudit.in_place
#print axioms GI.Verification.WindowConversionAudit.direct

end GI.Verification.WindowConversionAudit
