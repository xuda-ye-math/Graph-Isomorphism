import GIMachine.First.Atom.Extract.Result

/-!
# Independent program checks for the faithful atom

These checks expose single-register input and output words and actual
halting states. The program family and both polynomial constants are
chosen before the faithful domain, its group, its generators and the
register offset. The second check takes the normal-piece compiler as
an explicit input.
-/

noncomputable section

namespace GI.Verification.FirstAtomExtractAudit

open GI.Service GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.Formula
open GI.Faithful (Perm)

structure Power where
  n : ℕ
  g : Perm n

def powerInput (x : Power) := (Codec.permutation x.n).put x.g

theorem prime_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (v : View) (g : v.G) (hne : g ≠ 1)
      (s : State), high k s → ∃ t, Halts ⟨[P k],s.set 0 ((Codec.permutation v.n).put (v.act g))⟩ t
        (s.set 0 ((Codec.permutation v.n).put (v.act (v.D.primeOrder g hne).val))) ∧
      t ≤ A * (((Codec.permutation v.n).put (v.act g)).length+1)^b := by
  have h := Restrict.input powerInput
  have hn : Num (Restrict.single powerInput) Power.n := by
    apply h.headField.congr
    intro a
    rw [powerInput,permutation_put,field_zero]
  have hg : Scan.Table (Restrict.single powerInput) Power.g := h
  obtain ⟨P,A,b,run⟩ := Restrict.single_program (Prime.result hn hg)
  refine ⟨P,A,b,?_⟩
  intro k v g hne s high
  obtain ⟨t,halt,le⟩ := run k ⟨v.n,v.act g⟩ s high
  rw [primeOrder_eq,map_pow,← orderOf_injective v.act v.faithful g]
  exact ⟨t,halt.halts,le⟩

def pairs (p : Bits × Bits) :=
  ∃ t : Extract.Task, p.1 = Codec.nat.put t.v.n ++ t.word ∧
    p.2 = t.serialize (t.v.D.faithfulAtom t.gens t.generates).val

def family (z : Subtype pairs) := Classical.choose z.property

theorem atom_program (hp : PieceComputer) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (v : View) [Nontrivial v.G]
      (l : List v.G) (hl : listGroup l = ⊤) (s : State), high k s →
      let u := Codec.nat.put v.n ++ (Codec.permutation v.n).list.put (l.map v.act)
      ∃ t, Halts ⟨[P k],s.set 0 u⟩ t
        (s.set 0 ((Codec.permutation v.n).put (v.act (v.D.faithfulAtom l hl).val))) ∧
        t ≤ A * (u.length+1)^b := by
  let input := fun z : Subtype pairs => z.val.1
  let output := fun z : Subtype pairs => z.val.2
  have h : Word (Restrict.single input)
      (fun z => Codec.nat.put (family z).v.n ++ (family z).word) :=
    (Restrict.input input).congr (fun z => (Classical.choose_spec z.property).1)
  have hn : Num (Restrict.single input) (fun z => (family z).v.n) :=
    h.headField.congr (fun _ => field_zero _ _)
  have hw : Word (Restrict.single input) (fun z => (family z).word) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hf : Word (Restrict.single input) output :=
    (Extract.Task.result hp family hn hw).congr (fun z => (Classical.choose_spec z.property).2.symm)
  obtain ⟨P,A,b,run⟩ := Restrict.single_program hf
  refine ⟨P,A,b,?_⟩
  intro k v inst l hl s high u
  let j : Extract.Task := @Extract.Task.mk v inst l hl
  let z : Subtype pairs := ⟨(u,j.serialize (v.D.faithfulAtom l hl).val),j,rfl,rfl⟩
  obtain ⟨t,halt,le⟩ := run k z s high
  exact ⟨t,halt.halts,le⟩

#print axioms prime_program
#print axioms atom_program
#print axioms GI.RAM.First.Atom.primeOrder_eq
#print axioms GI.RAM.First.Atom.Prime.product_eq
#print axioms GI.RAM.First.Atom.Prime.result
#print axioms GI.RAM.First.Atom.Extract.Task.agrees
#print axioms GI.RAM.First.Atom.extract

end GI.Verification.FirstAtomExtractAudit
