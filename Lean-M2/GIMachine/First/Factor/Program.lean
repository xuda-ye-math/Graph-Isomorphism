import GIMachine.First.Factor.Batch
import GIMachine.First.Wreath.View
import GIMachine.First.Restrict.Single

/-!
# Constructing the two visible generator lists from one task packet

The image generators precede the original numbered task. The length
of this first variable-sized field is read from its count and arity.
-/

namespace GI.RAM.First.Factor

open Formula GI.Tables
open GI.Faithful (Perm)

structure Data where
  t : Tables.Packet
  ys : List (Perm t.rows)

namespace Data

def lists (v : Data) := (Codec.permutation v.t.rows).list.put v.ys

def input (v : Data) := (Codec.nat.put v.t.rows ++ v.lists) ++ v.t.encode

noncomputable def showList (v : Data) (ys : List (Perm v.t.rows)) :=
  (Tables.Packet.columnCodec v.t.degree v.t.rows).list.put (generators v.t.body.1 ys)

noncomputable def output (v : Data) := Codec.nat.put v.t.degree ++ (Codec.nat.put v.t.rows ++
  (v.showList [] ++ (v.showList v.ys ++ v.input)))

theorem word : Word (Restrict.single input) output := by
  let Γ := Restrict.single input
  have h := Restrict.input input
  have b : Num Γ (fun v => v.t.rows) :=
    h.headField.congr (fun v => by rw [input,List.append_assoc,field_zero])
  have raw : Word Γ (fun v => v.lists ++ v.t.encode) :=
    (h.afterFields (Num.const _ 1)).congr (fun v => by
      rw [input,List.append_assoc,Restrict.after_one])
  have n := ((b.add (Num.const _ 1)).mul raw.headField).add (Num.const _ 1)
  have t : Word Γ (fun v => v.t.encode) :=
    (raw.afterFields n).congr (fun v => Blocks.after_list v.ys v.t.encode)
  have ys : Image.PermList Γ Data.ys :=
    (Restrict.before_word raw t).congr (fun _ => Restrict.before_append _ _)
  have s := Restrict.degree_num (t := Data.t) t
  have xs : Scan.Batch Γ (fun v => v.t.body.1) := Restrict.columns_word (t := Data.t) t
  have lo := generators_word s b xs (Image.PermList.empty (fun v : Data => v.t.rows))
  have hi := generators_word s b xs ys
  exact s.put.append (b.put.append (Word.append lo (Word.append hi h)))

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Data) (x : State), high k x →
      RunsTo (P k) (x.set 0 t.input) (x.set 0 t.output) (A*(t.input.length+1)^b) :=
  Restrict.single_program word

end Data

end GI.RAM.First.Factor
