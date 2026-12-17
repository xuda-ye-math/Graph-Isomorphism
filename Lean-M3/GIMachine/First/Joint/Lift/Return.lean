import GIMachine.First.Joint.Lift.Cell
import GIMachine.First.Lift.Action
import GIMachine.First.Restrict.Single

/-!
# Projecting a joint reply to its first permutation domain

A joint permutation preserves the first block. Reading its images there
recovers the original permutation without sifting. The generator count,
order, repetitions and optional tag all survive the projection.
-/

namespace GI.RAM.First.Joint.Lift.Return

open Formula GI.Tables
open GI.Faithful (Perm Payload)

variable {p n : ℕ}

def input (q : Answer (Perm p × Perm n)) :=
  Codec.nat.put p ++ (Codec.nat.put n ++ (Payload.cosetCodec (p+n)).option.put
    (q.map (GeneratorCoset.project (First.Lift.block p n))))

def output (q : Answer (Perm p × Perm n)) :=
  Codec.nat.put p ++ (Payload.cosetCodec p).option.put
    (q.map (GeneratorCoset.project (MonoidHom.fst _ _)))

theorem default_eq (q : Answer (Perm p × Perm n)) :
    (q.map (GeneratorCoset.project (First.Lift.block p n))).getD ⟨[],1⟩ =
      (q.getD ⟨[],1⟩).project (First.Lift.block p n) := by
  cases q with
  | none => simp [GeneratorCoset.project]
  | some z => rfl

section Formula

variable {α : Type} {Γ : Context α} {p n : α → ℕ}
    {q : ∀ a, Answer (Perm (p a) × Perm (n a))}

theorem project_word (hp : Num Γ p) (hn : Num Γ n)
    (hq : Word Γ (fun a => (Payload.cosetCodec (p a+n a)).option.put
      ((q a).map (GeneratorCoset.project (First.Lift.block (p a) (n a)))))) :
    Word Γ (fun a => (Payload.cosetCodec (p a)).option.put
      ((q a).map (GeneratorCoset.project (MonoidHom.fst _ _)))) := by
  let z := fun a => (q a).getD ⟨[],1⟩
  have data : Word Γ (fun a => (Payload.cosetCodec (p a+n a)).put
      ((z a).project (First.Lift.block (p a) (n a)))) :=
    (unwrap_word (hp.add hn) hq).congr
      (fun a => congrArg (Payload.cosetCodec _).put (default_eq (q a)))
  obtain ⟨gens,rep⟩ := read_word (hp.add hn) data
  have gs := Atom.Pointwise.left_list (fun a => (z a).generators) (fun _ => Prod.fst)
    (fun a => First.Lift.block (p a) (n a)) hp hn gens (fun _ => First.Lift.left)
  have shift := Atom.Pointwise.left_table (m := n) (p := fun a => (z a).rep.1) hp rep
    (fun _ => First.Lift.left _)
  apply (hq.iteTop ((Word.bit Γ true).append (Word.append gs shift)) (Word.bit Γ false)).congr
  intro a
  dsimp only [z]
  cases q a <;> rfl

theorem word (h : Word Γ (fun a => input (q a))) : Word Γ (fun a => output (q a)) := by
  have hp : Num Γ p := h.headField.congr (fun _ => field_zero _ _)
  have hn : Num Γ n := (h.field (Num.const _ 1)).congr (fun _ => by
    rw [input,field_succ,field_zero])
  apply hp.put.append
  apply project_word (q := q) hp hn
  exact (h.afterFields (Num.const _ 2)).congr
    (fun _ => by rw [input,Restrict.after_succ,Restrict.after_one])

end Formula

structure Data where
  p : ℕ
  n : ℕ
  q : Answer (Perm p × Perm n)

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {p n : ℕ}
      (q : Answer (Perm p × Perm n)) (s : State), high k s →
      RunsTo (P k) (s.set 0 (input q)) (s.set 0 (output q)) (A * ((input q).length + 2)^b) := by
  have run := word (q := Data.q) (Restrict.input (fun z : Data => input z.q))
  obtain ⟨P,A,b,h⟩ := Restrict.single_program run
  refine ⟨P,A,b,?_⟩
  intro k p n q s hs
  exact (h k ⟨p,n,q⟩ s hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end GI.RAM.First.Joint.Lift.Return
