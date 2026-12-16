import Isomorphism.Rooted.Scan.Correct
import GIMachine.Graph.Rooted.Commands

/-!
# Independent checks of the formula compiler and final scan

The checks below quantify over actual finite programs before the input
sizes, words, graph pairs and register states. They expose exact halting
states and total work bounds, including on empty and malformed input.
-/

namespace GI.Verification.FormulaAudit

open GI.RAM GI.RAM.Formula

private def input : Context (ℕ × Bits) :=
  ⟨Bool, fun b x => if b then ones x.1 else x.2⟩

private def reg : Bool → ℕ := fun b => if b then 7 else 14

theorem lookup_program :
    ∃ (p : Program) (A k : ℕ), ∀ (s : State) (i : ℕ) (w : Bits),
      s.reg 7 = ones i → s.reg 14 = w → (∀ j, 40 ≤ j → s.reg j = []) →
      ∃ c, Halts ⟨[p], s⟩ c (s.set 33
        (Codec.nat.put (((readField i w).map Prod.fst).getD 0) ++ s.reg 33)) ∧
        c ≤ A * (i+w.length+1)^k := by
  have index : Num input Prod.fst := Word.input input true
  have table : Word input Prod.snd := Word.input input false
  obtain ⟨p, A, k, run⟩ := (table.field index).put.compile reg 33 40
    (by rintro (_ | _) <;> decide) (by decide) (by rintro (_ | _) <;> decide)
  refine ⟨p, A, k, fun s i w hi hw hf => ?_⟩
  obtain ⟨c, ex, bound⟩ := run s (i,w) (i+w.length)
    (by rintro (_ | _); exact hw; exact hi)
    (by rintro (_ | _) <;> simp [input]) hf
  have e : field w i = ((readField i w).map Prod.fst).getD 0 := by
    unfold field
    cases readField i w <;> rfl
  rw [← e]
  exact ⟨c, ex.halts, bound⟩

private structure Tables where
  n : ℕ
  old : Fin n → ℕ
  patch : Fin n → ℕ

private def vectors : Context Tables :=
  ⟨Bool, fun b x => (Codec.nat.vector x.n).put (if b then x.patch else x.old)⟩

private theorem merged : Word vectors (fun x => (Codec.nat.vector x.n).put
    (fun i => if x.patch i = 0 then x.old i else x.patch i)) := by
  have old : Word vectors (fun x => (Codec.nat.vector x.n).put x.old) := Word.input vectors false
  have patch : Word vectors (fun x => (Codec.nat.vector x.n).put x.patch) := Word.input vectors true
  have header : Num vectors Tables.n := old.headField.congr (by
    intro x
    change field (Codec.nat.put (List.ofFn x.old).length ++ fields (List.ofFn x.old)) 0 = _
    rw [field_zero, List.length_ofFn])
  have key := (Num.finIndex vectors Tables.n).add (Num.const _ 1)
  have a := ((old.liftFin Tables.n).field key).congr
    (n := fun z => z.1.old z.2) (fun _ => field_vector ..)
  have b := ((patch.liftFin Tables.n).field key).congr
    (n := fun z => z.1.patch z.2) (fun _ => field_vector ..)
  exact Word.vector header (f := fun x i => if x.patch i = 0 then x.old i else x.patch i)
    (Num.iteEq b (Num.const _ 0) a b)

theorem overlay_program :
    ∃ (p : Program) (A k : ℕ), ∀ (s : State) (n : ℕ) (old patch : Fin n → ℕ),
      s.reg 14 = (Codec.nat.vector n).put old →
      s.reg 7 = (Codec.nat.vector n).put patch →
      (∀ j, 40 ≤ j → s.reg j = []) →
      ∃ c, Halts ⟨[p], s⟩ c (s.set 33
        ((Codec.nat.vector n).put (fun i => if patch i = 0 then old i else patch i) ++ s.reg 33)) ∧
        c ≤ A * ((s.reg 14).length + (s.reg 7).length + 1)^k := by
  obtain ⟨p, A, k, run⟩ := merged.compile reg 33 40
    (by rintro (_ | _) <;> decide) (by decide) (by rintro (_ | _) <;> decide)
  refine ⟨p, A, k, fun s n old patch ho hp hf => ?_⟩
  obtain ⟨c, ex, bound⟩ := run s ⟨n, old, patch⟩ ((s.reg 14).length + (s.reg 7).length)
    (by rintro (_ | _); exact ho; exact hp)
    (by rintro (_ | _) <;> simp [vectors, ho, hp]) hf
  exact ⟨c, ex.halts, bound⟩

open GI.Graph GI.Graph.Rooted GI.Graph.Rooted.Pair

/-- Instantiation with the rooted caller's actual registers. Register 30
and the degree in register 40 have no size or content restriction. -/
theorem scan_program :
    ∃ (p : Program) (A k : ℕ), ∀ (s : State) (size : ℕ),
      (∀ i, 40 < i → s.reg i = []) →
      (∀ i, i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 24 ∨ 31 ≤ i ∧ i ≤ 36 →
        (s.reg i).length ≤ size) →
      ∀ {n j w : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n},
      (s.reg 7).length = n → (s.reg 9).length = a.val + 1 →
      ∀ h : (RAM.Rooted.current s).Represents (U G H a b) (R G H a b) j (label G H a b),
      h.Valid w (s.reg 33).length (s.reg 32) →
      explored (U G H a b) (R G H a b) j = Set.univ →
      ∃ (result : Option (Map G H a b)) (c : ℕ),
        (result = none ↔ ¬ Nonempty (Map G H a b)) ∧
        Halts ⟨[p], s⟩ c (s.set 0 (wire result)) ∧ c ≤ A * (size+1)^k := by
  obtain ⟨p, _, ⟨A, k, price⟩, run⟩ := RAM.Rooted.finish_command (deg := 40) le_rfl
  refine ⟨p, A, k, ?_⟩
  intro s size free bounds n j w G H a b hn ha h hv full
  obtain ⟨result, ok, word⟩ := finish_correct hv full
  obtain ⟨⟨c, ex, cost⟩, _⟩ := run s size ⟨free, bounds⟩
  have order : RAM.Rooted.order s = n := hn
  have left : RAM.Rooted.left s = a.val := by rw [RAM.Rooted.left, ha, Nat.add_sub_cancel]
  rw [RAM.Rooted.finishCall, order, left, RAM.Rooted.buffer, word] at ex
  exact ⟨result, c, ok, ex.halts, cost.trans (price size)⟩

#print axioms Word.compile
#print axioms Word.letWord
#print axioms Word.tabulate
#print axioms Num.sum
#print axioms Num.sub
#print axioms Num.mul
#print axioms Num.field
#print axioms lookup_program
#print axioms overlay_program
#print axioms Picture.Computable.equalPacket
#print axioms Picture.Computable.colorPacket
#print axioms Picture.Computable.edgePacket
#print axioms finish_word
#print axioms finish_correct
#print axioms scan_program

end GI.Verification.FormulaAudit
