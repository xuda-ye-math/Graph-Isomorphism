import Isomorphism.Quartic.Affine.Letters.Result
import GIMachine.Quartic.Affine.Letters.Scale
import GIMachine.Graph.Rooted.Formula.Assign

/-!
# Checks for the enumerated affine image

The machine receives only the affine packet, the numbered letter
cover, two rows and an upper bound. Neither a list of elements nor a
section of the cover is an input. The test below compares the output
directly with the projective condition on the original subgroup.
-/

noncomputable section

namespace GI.Verify.QuarticAffineLetters

open GI.Vector.Affine GI.Faithful GI.FiniteAlgebra.Transport
open GI.RAM GI.RAM.Formula GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.Quartic

structure Sample where
  p : ℕ
  d : ℕ
  m : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  u : M.G →* Perm m
  view : Descent.View M u
  x : Job M
  C : M.LetterCover
  v : M.V
  w : M.V
  bound : ℕ
  limit : C.count.factorial ≤ bound

attribute [instance] Sample.prime Sample.finite Sample.equal

namespace Sample

variable (z : Sample)

def input (i : Fin 5) : Bits :=
  match i.val with
  | 0 => packet z.u z.x
  | 1 => Principal.coverCode z.u z.C
  | 2 => Elimination.row z.M.coords.tests z.v
  | 3 => Elimination.row z.M.coords.tests z.w
  | _ => ones z.bound

def result := Letters.images.run z.C z.v z.w

def output := Solvable.reply (Merged.letters z.C) z.result

theorem projective (g : z.C.H) :
    z.C.project g ∈ answers z.result ↔ z.M.action.annihilator (z.M.action.act g.val z.v) =
      z.M.action.annihilator z.w := by
  rw [result, Letters.images.correct, (z.C.image_exact z.v z.w).1]
  exact z.M.projective_mem z.v z.w g.val

theorem failure : z.result = none ↔ ∀ g : z.C.H,
    z.M.action.annihilator (z.M.action.act g.val z.v) ≠ z.M.action.annihilator z.w := by
  constructor
  · intro he g hg
    have hm := (z.projective g).mpr hg
    rw [he] at hm
    exact hm
  · intro h
    cases he : z.result with
    | none => rfl
    | some a =>
      obtain ⟨g,hg⟩ := z.C.onto a.rep
      exact False.elim (h g ((z.projective g).mp (by
        rw [he,hg]
        exact mem_rightSet_self _ _)))

def payload := (z.input,z.output)

end Sample

abbrev Cases := Set.range Sample.payload

def pick (a : Cases) : Sample := a.property.choose

def ports : Context Cases := ⟨Fin 5,fun i a => (pick a).input i⟩

set_option maxHeartbeats 600000 in
theorem computation : Word ports (fun a => (pick a).output) := by
  have h : Data ports (M := fun a => (pick a).M)
      (fun a => (pick a).u) (fun a => (pick a).x) :=
    Data.read (Word.input ports (0 : Fin 5))
  have hc : Principal.Covered ports (M := fun a => (pick a).M)
      (fun a => (pick a).u) (fun a => (pick a).C) :=
    Principal.Covered.read (Word.input ports (1 : Fin 5))
  exact Letters.visible (M := fun a => (pick a).M) (b := fun a => (pick a).bound)
    h (fun a => (pick a).view) hc
    (fun a => (pick a).v) (fun a => (pick a).w)
    (Word.input ports (2 : Fin 5)) (Word.input ports (3 : Fin 5))
    (Word.input ports (4 : Fin 5)) (fun a => (pick a).limit)

theorem machine (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (z : Sample) (s : State) (n : ℕ),
      (∀ i : Fin 5, s.reg i.val = z.input i) → (∀ i, (z.input i).length ≤ n) →
      (∀ r, 5+k ≤ r → s.reg r = []) →
      RunsTo p s (s.set 0 z.output) (A * (n+1)^b) := by
  obtain ⟨p,_,⟨A,b,price⟩,run⟩ := computation.assign (fun i : Fin 5 => i.val)
    (dst := 0) (base := 5+k) (fun i => i.isLt.trans_le (Nat.le_add_right _ _)) (by omega)
  refine ⟨p,A,b,?_⟩
  intro z s n read bound free
  let a : Cases := ⟨z.payload,z,rfl⟩
  have eq : (pick a).payload = z.payload := a.property.choose_spec
  have hi : (pick a).input = z.input := congrArg Prod.fst eq
  have ho : (pick a).output = z.output := congrArg Prod.snd eq
  have hr : ∀ i : Fin 5, s.reg i.val = ports.val i a :=
    fun i => (read i).trans (congrFun hi i).symm
  have hb : ∀ i : Fin 5, (ports.val i a).length ≤ n := by
    intro i
    rw [← hr i,read i]
    exact bound i
  rw [← ho]
  exact (run s a n hr hb (by rw [show s.reg 0 = z.input 0 from read 0]; exact bound 0)
    free).mono (price n)

theorem determined (z w : Sample) (h : ∀ i : Fin 5, i.val < 4 → z.input i = w.input i) :
    z.output = w.output := by
  let x : Sample :=
    { z with
      bound := z.bound + w.bound
      limit := z.limit.trans (Nat.le_add_right _ _) }
  let y : Sample :=
    { w with
      bound := z.bound + w.bound
      limit := w.limit.trans (Nat.le_add_left _ _) }
  have he (i : Fin 5) : x.input i = y.input i := by
    fin_cases i
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · rfl
  obtain ⟨_,_,_,run⟩ := machine 0
  let s : State := ⟨fun i => if hi : i < 5 then x.input ⟨i,hi⟩ else [], fun _ => false⟩
  have free : ∀ i, 5+0 ≤ i → s.reg i = [] :=
    fun i hi => dite_eq_right (Nat.not_lt.mpr hi)
  have read (i : Fin 5) : s.reg i.val = x.input i := dite_eq_left i.isLt
  let n := Finset.univ.sup (fun i : Fin 5 => (x.input i).length)
  have bound (i : Fin 5) : (x.input i).length ≤ n :=
    Finset.le_sup (f := fun i : Fin 5 => (x.input i).length) (Finset.mem_univ i)
  obtain ⟨_,a,_⟩ := run x s n read bound free
  obtain ⟨_,b,_⟩ := run y s n (fun i => (read i).trans (he i))
    (fun i => by rw [← he i]; exact bound i) free
  exact congrArg (fun t : State => t.reg 0) (a.halts.unique b.halts).2

#print axioms Letters.factorial
#print axioms Letters.limits
#print axioms Letters.search_exact
#print axioms Letters.images
#print axioms Letters.read
#print axioms Letters.merge
#print axioms Letters.test
#print axioms Letters.visible
#print axioms Sample.projective
#print axioms Sample.failure
#print axioms computation
#print axioms machine
#print axioms determined

end GI.Verify.QuarticAffineLetters
