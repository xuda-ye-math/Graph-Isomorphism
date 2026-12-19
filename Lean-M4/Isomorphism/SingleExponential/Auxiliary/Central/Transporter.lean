import GIMachine.Auxiliary.SingleExponential.Central.Transporter
import Isomorphism.SingleExponential.Auxiliary.Central.Source

/-!
# The matrix of an induced block

Locate the destination using subgroup membership. Multiply the two
ordered transversal lifts with the input lift, then ask the subgroup
solver for the matrix at that exact lifted element.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Quartic.Inflation First.Affine.Chart

namespace Source

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {s : α → Source}

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

namespace Visible

variable (h : Visible Γ s)

include h

theorem count : Num Γ (fun i => (s i).packet.tails.length) :=
  Atom.Probe.length (fun i => (s i).q.v) (fun i => (s i).packet.tails) h.representatives

theorem representative (i : ∀ a, (s a).Slot) (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => (s a).q.v.act ((s a).representative (i a))) := by
  have r := Atom.Probe.get (l := fun a => (s a).packet.tails)
    (f := fun a => (s a).q.v.act) h.representatives h.input.degree (i := i) hi
  exact Word.congr (r.inv h.input.degree) (fun _ => by
    simp only [Source.representative,Central.Positions.representative,map_inv])

theorem residual (g : ∀ a, (s a).q.v.G)
    (hg : Scan.Table Γ (fun a => (s a).q.v.act (g a)))
    (i j : ∀ a, (s a).Slot) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => (s a).q.v.act ((s a).residual (g a) (i a) (j a))) := by
  have n := h.input.degree
  apply Word.congr ((((h.representative j hj).inv n).mul hg n).mul (h.representative i hi) n)
  intro a
  simp only [Source.residual,map_mul,map_inv]

theorem destination (g : ∀ a, (s a).q.v.G)
    (hg : Scan.Table Γ (fun a => (s a).q.v.act (g a)))
    (i : ∀ a, (s a).Slot) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((s a).destination (g a) (i a)).val) := by
  let n := fun a => (s a).packet.tails.length
  have r := h.liftFin n
  have p := r.residual (fun z => g z.1) (hg.liftFin n)
    (fun z => i z.1) Sigma.snd (hi.liftFin n) (Num.finIndex Γ n)
  apply locate h.count
  exact (r.member _ p).congr fun z =>
    congrArg bit (propext ((s z.1).at_destination _ _ _))

variable (x : ∀ a, (s a).q.E)
    (hg : Scan.Table Γ (fun a => (s a).q.v.act ((s a).q.D.p (x a))))
    (hx : Word Γ (fun a => (s a).q.x.op ((s a).q.matrix (x a))))
    (i : ∀ a, (s a).Slot) (hi : Num Γ (fun a => (i a).val))
include hg hx hi

theorem block :
    Word Γ (fun a => (s a).result.a.encode (s a).q.K ((s a).block (x a) (i a))) := by
  let g := fun a => (s a).q.D.p (x a)
  let j := fun a => (s a).destination (g a) (i a)
  have hj := h.destination g hg i hi
  have l := h.input.choice _ (h.representative j hj)
  have r := h.input.choice _ (h.representative i hi)
  have v := h.input.space
  have t := h.computed
  have key : Scan.Table Γ (fun a => (s a).q.v.act ((s a).key (x a) (i a)).val) :=
    Word.congr (h.residual g hg i j hi hj) fun a =>
      congrArg (fun y => (Codec.permutation _).put ((s a).q.v.act y))
        ((s a).word_label _ _).symm
  have mat : Word Γ (fun a => (s a).q.x.op ((s a).q.matrix ((s a).word (x a) (i a)))) := by
    have d := v.opInv (fun a => (s a).q.choice.matrix ((s a).representative (j a))) l
    have m := v.opMul _ (fun a => (s a).q.matrix (x a)) d hx
    apply (v.opMul _ (fun a => (s a).q.choice.matrix ((s a).representative (i a))) m r).congr
    exact fun a => congrArg (s a).q.x.op ((s a).word_matrix _ _).symm
  exact t.table.value _ (fun a => (s a).node.top) t.labels
    (fun a => (s a).key (x a) (i a)) key (fun a => (s a).word (x a) (i a))
    (fun _ => rfl) mat


end Visible
end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
