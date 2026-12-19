import Isomorphism.SingleExponential.Auxiliary.Central.Path

/-!
# One return step for the complement chain

The frame supplies the permutation list. Hence the reply packet needs
just the small dimension and the ordered labels. In the frozen part
of the path the previous packet remains valid without any operation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Labels

namespace Node

variable {α : Type} {Γ : Formula.Context α} {p : α → Node}

theorem Computed.packet {r : ∀ i, (p i).Reply} (h : Computed Γ r) :
    Word Γ (fun i => (r i).packet) :=
  writePair h.table.size.ones h.labels.tags

namespace Ready

variable (h : Ready Γ p)
include h

theorem unpack {r : ∀ i, (p i).Reply} (hw : Word Γ (fun i => (r i).packet)) :
    Computed Γ r := by
  obtain ⟨a,b⟩ := readPair hw
  exact ⟨⟨h.input.native,h.degree,a⟩,h.roots,b⟩

theorem room : Num Γ (fun i => (p i).q.room) := by
  have hb : Num Γ (fun i => 2 ^ (p i).q.v.n) :=
    h.cap.congr fun i => congrArg (2 ^ ·) (p i).degree
  have d := First.Affine.Chart.Locate.power hb 256
  have w := d.mul h.input.native.extension
  have c := Elimination.capacity_num h.input.native.prime w w
  have two := Num.const Γ 2
  have one := Num.const Γ 1
  have t := ((two.mul h.input.space.opCap).add one).add c
  exact ((two.mul d).add one).add
    ((First.Affine.Chart.Locate.power h.input.degree 2).mul ((two.mul t).add one))

theorem base (a : ∀ i, Subsingleton (p i).v.G) : Word Γ (fun i => (p i).result) := by
  let r := fun i => (p i).unit (a i)
  have t : Table.Visible Γ (fun i => (r i).table) :=
    ⟨h.input.native,h.degree,Num.const _ 1⟩
  have ht : Computed Γ (p := p) r := by
    refine ⟨t,Evaluate.Tagged.make h.roots ?_⟩
    apply (t.one.liftFin (fun i => (p i).s.length)).congr
    intro z
    exact congrArg (r z.1).table.tag ((a z.1).elim _ _)
  apply ht.packet.congr
  intro i
  exact congrArg Reply.packet ((p i).solve_unit (a i)).symm

theorem back (w : Word Γ (fun i => (p i).step.result)) :
    Word Γ (fun i => (p i).result) := by
  apply cases_word h.terminal
  · let e := @Subtype.val α (fun i => Subsingleton (p i).v.G)
    exact (h.reindex e).base (fun i => i.property)
  let e := @Subtype.val α (fun i => ¬Subsingleton (p i).v.G)
  let b : {i // ¬Subsingleton (p i).v.G} → Branch :=
    fun i => ⟨p i.val,not_subsingleton_iff_nontrivial.mp i.property⟩
  have a := h.reindex e
  have k := Branch.next (b := b) a
  have r := k.unpack (r := fun i => (b i).child.solve)
    ((w.reindex e).congr fun i => congrArg result (step_branch (b i)))
  exact (Branch.returnValue (b := b) a r).packet.congr fun i =>
    congrArg Reply.packet (solve_branch (b i)).symm

end Ready
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
