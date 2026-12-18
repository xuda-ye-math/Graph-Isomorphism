import GIMachine.First.Joint.Lift.Matrix

/-!
# A uniform program for a matrix of full preimages

The input contains three unary dimensions, the paired generators and
the projected matrix. Neither abstract group is a machine argument.
-/

noncomputable section

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables

structure Data where
  s : ℕ
  b : ℕ
  k : ℕ
  xs : Columns s b
  m : Matrix b k

namespace Data

def input (z : Data) := Codec.nat.put z.s ++ (Codec.nat.put z.b ++ (Codec.nat.put z.k ++
  ((Packet.columnCodec z.s z.b).list.put z.xs ++ (Packet.matrixCodec z.b z.k).put z.m)))

def output (z : Data) := (Packet.matrixCodec z.s z.k).put (matrix z.xs z.m)

theorem word : Word (Restrict.single input) output := by
  let Γ := Restrict.single input
  have h := Restrict.input input
  have hs : Num Γ Data.s := h.headField.congr (fun _ => field_zero _ _)
  have hb : Num Γ Data.b := (h.field (Num.const _ 1)).congr (fun _ => by
    rw [input,field_succ,field_zero])
  have hk : Num Γ Data.k := (h.field (Num.const _ 2)).congr (fun _ => by
    rw [input,field_succ,field_succ,field_zero])
  have body : Word Γ (fun z => (Packet.columnCodec z.s z.b).list.put z.xs ++
      (Packet.matrixCodec z.b z.k).put z.m) :=
    (h.afterFields (Num.const _ 3)).congr (fun _ => by
      rw [input,Restrict.after_succ,Restrict.after_succ,Restrict.after_one])
  have width := (hs.add hb).add (Num.const _ 2)
  have hm : Word Γ (fun z => (Packet.matrixCodec z.b z.k).put z.m) :=
    (body.afterFields ((width.mul body.headField).add (Num.const _ 1))).congr
      (fun z => Restrict.skips_pairs z.s z.b z.xs _)
  have hx : Scan.Batch Γ Data.xs :=
    (Restrict.before_word body hm).congr (fun _ => Restrict.before_append _ _)
  exact matrix_word hs hb hk hx hm

end Data

def job {H P : Type} [Group H] [Group P] {d s b k : ℕ}
    (D : Fixed.Projection d s b H P) (c : Cells P k) : Data :=
  ⟨s,b,k,D.base.gens.map (Factor.visible D),
    fun i j => (c i j).map (GeneratorCoset.project D.target)⟩

theorem program :
    ∃ (Q : ℕ → Program) (A e : ℕ), ∀ (r : ℕ) {H P : Type} [Group H] [Group P]
      {d s b k : ℕ} (D : Fixed.Projection d s b H P) (c : Cells P k) (u : State), high r u →
      RunsTo (Q r) (u.set 0 (job D c).input)
        (u.set 0 ((Packet.matrixCodec s k).put
          (fun i j => (D.cells c i j).map (GeneratorCoset.project D.base.action))))
        (A * ((job D c).input.length + 1)^e) := by
  obtain ⟨Q,A,e,run⟩ := Restrict.single_program Data.word
  refine ⟨Q,A,e,?_⟩
  intro r H P gH gP d s b k D c u hu
  have h := run r (job D c) u hu
  rw [← matrix_eq D c]
  exact h

end GI.RAM.First.Joint.Lift
