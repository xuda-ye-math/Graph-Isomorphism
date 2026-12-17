import GIMachine.First.Atom.Primitive.Result
import GIMachine.First.Atom.Route.Compile

/-!
# Separate program checks for the two directions of the primitive relay

The descending program receives a degree and the original generator
list. The returning program also receives the answer to that exact
recursive call. This answer is empty if the probe succeeded. Both
programs preserve the rest of the caller's machine state.
-/

noncomputable section

namespace GI.Verification.FirstAtomPrimitiveAudit

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.First.Atom.Route GI.RAM.Formula

structure Trial where
  j : Job
  primitive : j.v.D.ρ.Primitive

namespace Trial

variable (x : Trial)

def call := (Primitive.route x.j.v x.j.s x.j.hs x.primitive).target

def input := request (some x.j)

def childAnswer := response x.call

def result := packed ((x.j.v.D.primitivePiece x.j.s x.j.hs
  (recursive (Fintype.card x.j.v.X)) x.primitive).gens.map x.j.v.act)

def source (down : Bool) :=
  if down then x.input else Codec.nat.put x.input.length ++ (x.input ++ x.childAnswer)

def dest (down : Bool) := if down then request x.call else x.result

end Trial

variable {α : Type} {Γ : Context α} (x : α → Trial)

theorem directions
    (hi : Word Γ (fun a => (x a).input)) :
    Relay Γ (fun a => (x a).call) (fun a => (x a).result) := by
  have hn : Num Γ (fun a => (x a).j.v.n) := hi.headField.congr (fun _ => field_zero _ _)
  have hs : Image.PermList Γ (fun a => (x a).j.s.map (x a).j.v.act) :=
    (hi.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact Primitive.step (fun a => (x a).j.v) (fun a => (x a).j.s)
    (fun a => (x a).j.hs) (fun a => (x a).primitive) hn hs

theorem formula
    (down : Bool) (h : Word Γ (fun a => (x a).source down)) :
    Word Γ (fun a => (x a).dest down) := by
  cases down with
  | true => exact (directions x h).down
  | false =>
    have hl : Num Γ (fun a => (x a).input.length) :=
      h.headField.congr (fun _ => field_zero _ _)
    have ht : Word Γ (fun a => (x a).input ++ (x a).childAnswer) :=
      (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
    have hc : Word Γ (fun a => (x a).childAnswer) :=
      (ht.drop hl).congr (fun _ => List.drop_left)
    have hi : Word Γ (fun a => (x a).input) :=
      (Restrict.before_word ht hc).congr (fun _ => Restrict.before_append _ _)
    exact (directions x hi).up hc

def trace (down : Bool) (w : Bits × Bits) :=
  ∃ x : Trial, w.1 = x.source down ∧ w.2 = x.dest down

theorem programs (down : Bool) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Trial) (s : State), high k s →
      ∃ c, Halts ⟨[P k],s.set 0 (t.source down)⟩ c (s.set 0 (t.dest down)) ∧
        c ≤ A * ((t.source down).length+1)^b := by
  let v := fun w : Subtype (trace down) => Classical.choose w.property
  let src := fun w : Subtype (trace down) => w.val.1
  let dst := fun w : Subtype (trace down) => w.val.2
  have hw : Word (Restrict.single src) (fun w => (v w).source down) :=
    (Restrict.input src).congr (fun w => (Classical.choose_spec w.property).1)
  have result : Word (Restrict.single src) dst :=
    (formula v down hw).congr (fun w => (Classical.choose_spec w.property).2.symm)
  obtain ⟨P,A,b,run⟩ := Restrict.single_program result
  refine ⟨P,A,b,?_⟩
  intro k t s high
  let w : Subtype (trace down) := ⟨(t.source down,t.dest down),t,rfl,rfl⟩
  obtain ⟨c,hc,le⟩ := run k w s high
  exact ⟨c,hc.halts,le⟩

theorem complete : PieceComputer := Route.pieces (@Primitive.step)

#print axioms complete
#print axioms programs
#print axioms Primitive.step
#print axioms Primitive.stabilizer
#print axioms Primitive.hit
#print axioms Primitive.miss

end GI.Verification.FirstAtomPrimitiveAudit
