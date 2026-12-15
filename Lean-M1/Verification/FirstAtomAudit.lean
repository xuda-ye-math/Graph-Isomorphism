import GIMachine.First.Atom.Result

/-!
# Checking exact bottom-section atom search as a bit program

The program and its polynomial bound are chosen before the image task,
the group, and the upper node. The program reads the degree followed
by the upper generators. No representation of the group, its order,
or any of the intermediate subgroups is part of the input.
-/

noncomputable section

namespace GI.Verification.FirstAtomAudit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom GI.Tables.Fixed

structure Case where
  d : ℕ
  k : ℕ
  x : ImageTask d k
  U : Node x
  strict : (Node.bot x).group < U.group

def input (c : Case) : Bits :=
  Codec.nat.put c.x.b ++ (Codec.permutation c.x.b).list.put (c.U.gens.map c.x.P.subtype)

def output (c : Case) : Bits :=
  (Codec.permutation c.x.b).put ((Node.bot c.x).findAtom c.U c.strict).elem.val

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k d l : ℕ) (x : ImageTask d l) (U : Node x)
      (h : (Node.bot x).group < U.group) (s : State), high k s →
      let u := Codec.nat.put x.b ++ (Codec.permutation x.b).list.put (U.gens.map x.P.subtype)
      let a := (Node.bot x).findAtom U h
      a.elem ∈ U.group ∧ a.elem ≠ 1 ∧
        ∃ t, Halts ⟨[P k],s.set 0 u⟩ t (s.set 0 ((Codec.permutation x.b).put a.elem.val)) ∧
          t ≤ A * (u.length + 1)^b := by
  have hw := Restrict.input input
  have hn : Num (Restrict.single input) (fun c => c.x.b) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have hg : Image.PermList (Restrict.single input) (fun c => c.U.gens.map c.x.P.subtype) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hp : Word (Restrict.single input) output :=
    Atom.find Case.x Case.U Case.strict hn hg
  obtain ⟨P,A,b,run⟩ := Restrict.single_program hp
  refine ⟨P,A,b,?_⟩
  intro k d l x U h s free u a
  obtain ⟨t,ex,le⟩ := run k ⟨d,l,x,U,h⟩ s free
  exact ⟨a.inside,fun e => a.outside (Subgroup.mem_bot.mpr e),t,ex.halts,le⟩

theorem child_bound (j : Route.Job) (u : Route.Job) (h : j.route.target = some u) :
    u.v.n < j.v.n ∧ u.s.length ≤ max j.s.length (j.v.n ^ 2) ∧
    (Route.request (some u)).length ≤ Route.capacity (some j) ∧
    (Route.response (some u)).length ≤ Route.capacity (some j) := by
  have hc := Route.Port.capacity_le j j.route
  rw [h] at hc
  exact ⟨j.route.smaller u h,j.route.short u h,
    (Route.request_le _).trans hc,(Route.response_le _).trans hc⟩

#print axioms Route.iterate_eq
#print axioms Route.piece_step
#print axioms Route.Relay.invoke
#print axioms Route.Stable.step
#print axioms Route.Coarse.step
#print axioms Route.Primitive.step
#print axioms Route.Job.transition
#print axioms Atom.pieces
#print axioms Atom.faithful
#print axioms Atom.finder
#print axioms Atom.find
#print axioms child_bound
#print axioms program

end GI.Verification.FirstAtomAudit
