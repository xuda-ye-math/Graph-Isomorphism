import GIMachine.First.Atom.General.Result

/-!
# Uniformity checks for arbitrary quotient atoms

A selected lift is computed in place from a selector parameter,
a degree, and two lists. The bit program precedes all choices of
carrier types, homomorphisms, groups and generator lists.
A separate check specializes to a strict pair of image nodes with
no selector parameter at the input.
-/

noncomputable section

namespace GI.Verification.FirstGeneralAtom

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom GI.Tables.Fixed

namespace Uniform

open GI.RAM.First.Atom.General

variable {C : Selector}

def io (x : General.Task C) := (request (some x),response (some x))

def exampleTask (u : Set.range (@io C)) : General.Task C := Classical.choose u.property

theorem halts (C : Selector) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (x : General.Task C) (s : State), high k s →
      let u := Codec.nat.put x.d ++ (Codec.nat.put x.q.v.n ++
        ((Codec.permutation x.q.v.n).list.put (x.q.s.map x.q.v.act) ++
          (Codec.permutation x.q.v.n).list.put (x.q.t.map x.q.v.act)))
      ∃ t, Halts ⟨[P k],s.set 0 u⟩ t
        (s.set 0 ((Codec.permutation x.q.v.n).put (x.q.v.act x.z))) ∧
        t ≤ A * (u.length+1)^b := by
  let α := Set.range (@io C)
  let input := fun u : α => u.val.1
  let output := fun u : α => u.val.2
  let x := @exampleTask C
  have hx : ∀ u : α, io (x u) = u.val := fun u => Classical.choose_spec u.property
  have hi : Word (Restrict.single input) (fun u => request (some (x u))) :=
    (Restrict.input input).congr (fun u => congrArg Prod.fst (hx u).symm)
  obtain ⟨hn,hs,ht,hd⟩ := read x hi
  have ho : Word (Restrict.single input) output :=
    Word.congr (evaluate x hn hs ht hd) (fun u => congrArg Prod.snd (hx u))
  obtain ⟨P,A,b,run⟩ := Restrict.single_program ho
  refine ⟨P,A,b,?_⟩
  intro k j s free u
  obtain ⟨t,ex,le⟩ := run k ⟨io j,j,rfl⟩ s free
  exact ⟨t,ex.halts,le⟩

theorem stops (x : General.Task C) (i : ℕ) (hi : x.q.v.n < i) :
    (driver General.Task.next (@General.Task.step C) General.Task.next_size).go
      (some x) i = none := by
  let D := driver General.Task.next (@General.Task.step C) General.Task.next_size
  have h : rank (D.go (some x) i) ≤ x.q.v.n + 1 - i := D.rank_le (some x) i
  rw [Nat.sub_eq_zero_of_le hi] at h
  change D.go (some x) i = none
  cases e : D.go (some x) i with
  | none => rfl
  | some y =>
    rw [e,rank] at h
    exact (Nat.not_succ_le_zero _ h).elim

end Uniform

structure Section where
  d : ℕ
  k : ℕ
  x : ImageTask d k
  B : Node x
  U : Node x
  strict : B.group < U.group

def data (j : Section) (V : Node j.x) : Bits :=
  (Codec.permutation j.x.b).list.put (V.gens.map j.x.P.subtype)

def input (j : Section) := Codec.nat.put j.x.b ++ (data j j.U ++ data j j.B)

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k d l : ℕ) (x : ImageTask d l) (B U : Node x)
      (h : B.group < U.group) (s : State), high k s →
      let u := Codec.nat.put x.b ++
        ((Codec.permutation x.b).list.put (U.gens.map x.P.subtype) ++
          (Codec.permutation x.b).list.put (B.gens.map x.P.subtype))
      let a := B.findAtom U h
      a.elem ∈ U.group ∧ a.elem ∉ B.group ∧
        ∃ t, Halts ⟨[P k],s.set 0 u⟩ t (s.set 0 ((Codec.permutation x.b).put a.elem.val)) ∧
          t ≤ A * (u.length + 1)^b := by
  let Γ := Restrict.single input
  have hw := Restrict.input input
  have hn : Num Γ (fun j => j.x.b) := hw.headField.congr (fun _ => field_zero _ _)
  have lists : Word Γ (fun j => data j j.U ++ data j j.B) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have skip := ((hn.add (Num.const _ 1)).mul lists.headField).add (Num.const _ 1)
  have hB : Word Γ (fun j => data j j.B) :=
    (lists.afterFields skip).congr (fun j => General.after_list (j.U.gens.map j.x.P.subtype) _)
  have hU : Word Γ (fun j => data j j.U) :=
    (Restrict.before_word lists hB).congr (fun _ => Restrict.before_append _ _)
  have hf := generalFinder.find Section.x Section.B Section.U Section.strict hn hB hU
  obtain ⟨P,A,b,run⟩ := Restrict.single_program hf
  refine ⟨P,A,b,?_⟩
  intro k d l x B U h s free u a
  obtain ⟨t,ex,le⟩ := run k ⟨d,l,x,B,U,h⟩ s free
  exact ⟨a.inside,a.outside,t,ex.halts,le⟩

#print axioms General.Query.finish
#print axioms General.Query.descend
#print axioms General.Task.exists_child
#print axioms General.Task.next_size
#print axioms General.Task.stop
#print axioms General.Task.restore
#print axioms General.Task.proceed
#print axioms General.Task.step
#print axioms General.evaluate
#print axioms General.select
#print axioms generalFinder
#print axioms Uniform.halts
#print axioms Uniform.stops
#print axioms program

end GI.Verification.FirstGeneralAtom
