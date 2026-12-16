import Isomorphism.First.Caller.Restrict.Program

/-!
# End-to-end checks for the numbered orbit restriction

Expand the actual machine execution, packet decoding, preservation of
the local solutions and the shortened list bound. A small packet tests
duplicate letters, the order of the two orientations and variable cell
lengths in the same matrix.
-/

namespace GI.Verification.FirstRestrict

open GI.RAM GI.RAM.First.Restrict GI.Tables

theorem execution :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {G : Type} [Group G] {d p : ℕ}
      (R : Faithful.Numbered d p G) (t : Tables.Input G) (i : Fin t.rows) (s : State),
      (∀ j, 30+k ≤ j → s.reg j = []) →
      let u := t.orbit R i
      let q := finish true (u.packet R)
      ∃ c, Executes (P k) (s.set 0 (Codec.nat.put i.val ++ (t.packet R).encode))
        (s.set 0 q.encode) c ∧ c ≤ A*((t.packet R).encode.length+2)^b ∧
        Packet.decode q.encode = some q ∧
        q.body.1 = (u.packet R).body.1 ∧
        ∀ a b : Fin u.rows,
          (GeneratorCoset.interpret (q.body.2 a b)).solutions = R.action '' entries u.cell a b ∧
          ∀ z, q.body.2 a b = some z → z.generators.length ≤ p*p := by
  obtain ⟨P,A,b,run⟩ := program true
  refine ⟨P,A,b,?_⟩
  intro k G inst d p R t i s hh
  obtain ⟨c,exec,le⟩ := run k R t i s hh
  refine ⟨c,exec,le,Packet.decode_encode _,rfl,?_⟩
  intro a b
  have exactCell := Window.Compact.exact (((t.orbit R i).packet R).body.2 a b)
  exact ⟨exactCell.1.trans ((t.orbit R i).visible_cell R a b), exactCell.2⟩

def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def sample : Packet :=
  ⟨1,3,[(1,cycle),(1,cycle)],fun a b =>
    if a = b then some ⟨[1,1],1⟩ else if a = 1 then some ⟨[],1⟩ else none⟩

theorem orientation : children sample 0 = [2,2,1,1] ∧ rounds sample 0 1 = [0,2,1] := by decide

theorem cells :
    cell 1 3 (matrix sample) 0 1 = [false] ∧
    cell 1 3 (matrix sample) 1 0 = (Faithful.Payload.cosetCodec 1).option.put (some ⟨[],1⟩) ∧
    cell 1 3 (matrix sample) 2 2 = (Faithful.Payload.cosetCodec 1).option.put (some ⟨[1,1],1⟩) :=
  ⟨cell_eq sample (0 : Fin 3) (1 : Fin 3), cell_eq sample (1 : Fin 3) (0 : Fin 3),
    cell_eq sample (2 : Fin 3) (2 : Fin 3)⟩

#print axioms execution
#print axioms orientation
#print axioms cells
#print axioms GI.RAM.First.Restrict.rounds_eq
#print axioms GI.RAM.First.Restrict.roster_word
#print axioms GI.RAM.First.Restrict.pairList_eq
#print axioms GI.RAM.First.Restrict.select_word
#print axioms GI.RAM.First.Restrict.compact_word
#print axioms GI.RAM.First.Restrict.Shift.run
#print axioms GI.RAM.First.Restrict.raw_program
#print axioms GI.RAM.First.Restrict.short_program
#print axioms GI.Graph.FirstPlans.Frame.Orbits.unrestricted_program
#print axioms GI.Graph.FirstPlans.Frame.Orbits.compressed_program
#print axioms GI.Graph.FirstPlans.Frame.Orbits.restriction

end GI.Verification.FirstRestrict
