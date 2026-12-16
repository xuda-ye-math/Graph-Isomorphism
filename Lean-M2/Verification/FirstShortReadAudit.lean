import Isomorphism.First.Alternative.Short.Read.Write
import GIMachine.First.Restrict.Single

/-!
# Independent checks of the short packet formulas

Exchange two consecutive packets by parsing and reassembling their rows.
The two headers are independent. An arbitrary tail follows both packets.
Also check that the two projections of a short request are available at
exactly the same generator index.
-/

namespace GI.Verification.FirstShortRead

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead
open GI.RAM.First.Restrict (single_program single input)

abbrev Job := Faithful.Packet × Faithful.Packet × Bits

def wire (w : Job) := w.1.encode ++ (w.2.1.encode ++ w.2.2)

def exchanged (w : Job) := w.2.1.encode ++ (w.1.encode ++ w.2.2)

theorem exchange :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (w : Job) (s : State), First.high k s →
      RunsTo (P k) (s.set 0 (wire w)) (s.set 0 (exchanged w)) (A*((wire w).length+1)^b) := by
  obtain ⟨left, rest⟩ := ShortRead.parse (p := fun w : Job => w.1)
    (tail := fun w => w.2.1.encode ++ w.2.2) (input wire)
  obtain ⟨right, suffix⟩ := ShortRead.parse (p := fun w : Job => w.2.1)
    (tail := fun w => w.2.2) rest
  exact single_program (right.write.append (left.write.append suffix))

theorem paired {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ a, Faithful.Short (d a)}
    (h : Word Γ (fun a => (r a).encode)) :
    Row (Γ.bindFin (fun a => (r a).left.generators.length))
      (fun x => Faithful.Packet.row ((r x.1).first ((r x.1).left.generators.get x.2))) ∧
    Row (Γ.bindFin (fun a => (r a).left.generators.length))
      (fun x => Faithful.Packet.row ((r x.1).second ((r x.1).left.generators.get x.2))) := by
  obtain ⟨top, small⟩ := parseShort (r := r) h
  have left := top.left
  have right := small.left
  simp only [Faithful.TopQuestion.packet, Faithful.Short.topQuestion,
    Faithful.Short.localPacket, Faithful.Packet.rows, GeneratorCoset.project, List.map_map,
    Function.comp_def] at left right
  exact ⟨Rows.mapped (l := fun a => (r a).left.generators)
      (f := fun a g => Faithful.Packet.row ((r a).first g)) left,
    Rows.mapped (l := fun a => (r a).left.generators)
      (f := fun a g => Faithful.Packet.row ((r a).second g)) right⟩

def emptyRow : Faithful.Row 0 0 := (fun _ => 1, 1)

def zero : Faithful.Packet where
  degree := 0
  blocks := 0
  groups := ([], [], [])
  cosets := (([], emptyRow), ([emptyRow, emptyRow], emptyRow))

theorem zero_layout :
    zero.encode = fields [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0] := by decide

#print axioms Fixed.permutation
#print axioms Fixed.pair
#print axioms Fixed.many
#print axioms Fixed.vector
#print axioms Fixed.entry
#print axioms Fixed.one
#print axioms Fixed.counted
#print axioms Fixed.entries
#print axioms row_fields
#print axioms width_num
#print axioms readRow
#print axioms readRows
#print axioms layout
#print axioms ShortRead.parse
#print axioms parseExact
#print axioms parseShort
#print axioms Row.pull
#print axioms Rows.mapped
#print axioms ShortRead.mapped
#print axioms Row.write
#print axioms Rows.write
#print axioms Packet.write
#print axioms exchange
#print axioms paired
#print axioms zero_layout

end GI.Verification.FirstShortRead
