import GIModel

/-!
# Independent reading of the public specification

The right side exposes the quantifier order, source and destination of each
witness, exact bit charges, malformed outputs and the two negative conditions.
-/

open GI

example : UniformGI ↔ ∃ (machine : RAM.Program) (C a b : Nat), 0 < C ∧
    ∀ (n d : Nat) (G H : SimpleGraph (Fin n)) (w : List Bool),
      (∀ v, (G.neighborSet v).ncard ≤ d) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      (∃ r s : Fin n → List (Fin n),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) ∧
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) ∧
        w = encodeInput r s) →
      ∃ (out : List Bool) (ans : Option (Equiv.Perm (Fin n))),
        (∃ (t : Nat) (final : RAM.State),
          RAM.Halts ⟨[machine], RAM.State.initial w⟩ t final ∧ final.reg 1 = out ∧
          w.length + t + out.length ≤
            C * 2 ^ (a * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ b) ∧
        (Codec.answer n).decode out = some ans ∧
        (match ans with
         | none => ¬ Nonempty (G ≃g H)
         | some f => ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
  have h : ∀ (n : Nat) (G H : SimpleGraph (Fin n)) (ans : Option (Equiv.Perm (Fin n))),
      Correct G H ans = (match ans with
         | none => ¬ Nonempty (G ≃g H)
         | some f => ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
    intro n G H ans
    cases ans <;> rfl
  unfold UniformGI Answers
  simp only [h]
  rfl

example (n : Nat) : (Codec.answer n).decode [] = none := rfl
example (n : Nat) : (Codec.answer n).decode [false] = some none := rfl
example (n : Nat) : (Codec.answer n).decode [false, true] = none := rfl
example : ((Codec.answer 0).decode [true, false]).isSome = true := by decide
example : Codec.readLabel 3 0 = none := rfl
example : Codec.readLabel 3 1 = some 0 := rfl
example : Codec.readLabel 3 3 = some 2 := rfl
example : Codec.readLabel 3 4 = none := rfl
example : (Codec.checkPerm (fun _ : Fin 2 => 0)).isSome = false := by decide
example : (Codec.checkPerm (Equiv.swap (0 : Fin 2) 1)).isSome = true := by decide

#print axioms GI.uniform_iff_rows
#print axioms GI.GraphEncoding.unique
#print axioms GI.GraphEncoding.order_eq
#print axioms GI.GraphEncoding.length_le
#print axioms GI.actualDegree_le_iff
#print axioms GI.Codec.checkPerm_iff
#print axioms GI.decodeInput_iff
#print axioms GI.exists_encoding
#print axioms GI.output_length_le
