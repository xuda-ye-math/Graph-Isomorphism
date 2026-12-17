import GIMachine.First.Joint.Lift.Cell
import GIMachine.First.Restrict.Assemble

/-!
# Lifting all entries of a projected matrix

Both indices range over the original row set. Each input cell is read
by its two indices, then its exact full preimage is written in the
same position. This works for empty matrices and independent degrees.
-/

noncomputable section

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables
open GI.Faithful (Payload)

variable {s b k : ℕ}

def matrix (xs : Columns s b) (m : Matrix b k) : Matrix s k :=
  fun i j => cell xs (m i j)

theorem matrix_eq {H P : Type} [Group H] [Group P] {d : ℕ}
    (D : Fixed.Projection d s b H P) (c : Cells P k) :
    matrix (D.base.gens.map (Factor.visible D))
      (fun i j => (c i j).map (GeneratorCoset.project D.target)) =
      fun i j => (D.cells c i j).map (GeneratorCoset.project D.base.action) :=
  funext fun i => funext fun j => cell_eq D (c i j)

section Formula

variable {α : Type} {Γ : Context α} {s b k : α → ℕ}
    {xs : ∀ a, Columns (s a) (b a)} {m : ∀ a, Matrix (b a) (k a)}

theorem entry_word (hs : Num Γ s) (hb : Num Γ b) (hk : Num Γ k)
    (hx : Scan.Batch Γ xs) (hm : Word Γ (fun a => (Packet.matrixCodec (b a) (k a)).put (m a)))
    {i j : ∀ a, Fin (k a)} (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => (Payload.cosetCodec (s a)).option.put (matrix (xs a) (m a) (i a) (j a))) :=
  cell_word hs hb hx ((Restrict.cell_word hb hk hm hi hj).congr
    (fun a => Restrict.cell_eq ⟨b a,k a,[],m a⟩ (i a) (j a)))

theorem row_word (hs : Num Γ s) (hb : Num Γ b) (hk : Num Γ k)
    (hx : Scan.Batch Γ xs) (hm : Word Γ (fun a => (Packet.matrixCodec (b a) (k a)).put (m a)))
    {i : ∀ a, Fin (k a)} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => ((Payload.cosetCodec (s a)).option.vector (k a)).put
      (matrix (xs a) (m a) (i a))) := by
  apply Restrict.vector_word (c := fun a => (Payload.cosetCodec (s a)).option)
    (f := fun a => matrix (xs a) (m a) (i a)) hk
  exact entry_word (hs.liftFin k) (hb.liftFin k) (hk.liftFin k) (hx.liftFin k) (hm.liftFin k)
    (i := fun z => i z.1) (j := Sigma.snd) (hi.liftFin k) (Num.finIndex Γ k)

theorem matrix_word (hs : Num Γ s) (hb : Num Γ b) (hk : Num Γ k)
    (hx : Scan.Batch Γ xs) (hm : Word Γ (fun a => (Packet.matrixCodec (b a) (k a)).put (m a))) :
    Word Γ (fun a => (Packet.matrixCodec (s a) (k a)).put (matrix (xs a) (m a))) := by
  apply Restrict.vector_word (c := fun a => (Payload.cosetCodec (s a)).option.vector (k a))
    (f := fun a => matrix (xs a) (m a)) hk
  exact row_word (hs.liftFin k) (hb.liftFin k) (hk.liftFin k) (hx.liftFin k) (hm.liftFin k)
    (i := Sigma.snd) (Num.finIndex Γ k)

end Formula

end GI.RAM.First.Joint.Lift
