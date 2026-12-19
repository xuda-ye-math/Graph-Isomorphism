import Isomorphism.SingleExponential.Auxiliary.Central.Transporter

/-!
# Induced matrices in numbered coordinates

The outer coordinate is the coset position. The inner coordinate is
the subgroup basis number. The returned table represents the action
of the supplied lift, including its scalar.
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

open First.Quartic.LabelScheme

namespace Visible

variable (h : Visible Γ s)

include h

theorem axes : Axes.Visible Γ (fun i => (s i).q.K) (fun i => (s i).axes) :=
  ⟨h.input.native.field,h.count.mul h.computed.table.size⟩

variable (x : ∀ a, (s a).q.E)
    (hg : Scan.Table Γ (fun a => (s a).q.v.act ((s a).q.D.p (x a))))
    (hx : Word Γ (fun a => (s a).q.x.op ((s a).q.matrix (x a))))

include hg hx

theorem entry (u v : ∀ a, (s a).Slot × (s a).result.r.I)
    (hu : Num Γ (fun a => ((s a).axes.number (u a)).val))
    (hv : Num Γ (fun a => ((s a).axes.number (v a)).val)) :
    Word Γ (fun a => (s a).q.K.scalar ((s a).representation.ρ (x a) (u a) (v a))) := by
  let a := fun i => Axes.fin (s i).packet.tails.length
  have r := h.computed.table.axes
  have i := r.first (a := a) u hu
  have j := r.first (a := a) v hv
  have d := h.destination (fun i => (s i).q.D.p (x i)) hg (fun i => (v i).1) j
  have e : Num Γ (fun i => bit ((u i).1 =
      (s i).destination ((s i).q.D.p (x i)) (v i).1)) :=
    (bit_eq_num i d).congr fun _ => congrArg bit (propext Fin.ext_iff.symm)
  have b := h.block x hg hx (fun i => (v i).1) j
  have c := r.read (fun i => (s i).block (x i) (v i).1) b (fun i => (u i).2) (fun i => (v i).2)
    (r.second (a := a) u hu) (r.second (a := a) v hv)
  exact Entry.select _ e _ (fun _ => 0) c h.input.native.field.zero

theorem induced :
    Word Γ (fun a => (s a).axes.encode (s a).q.K ((s a).representation.ρ (x a))) := by
  apply h.axes.make
  intro β Δ e r he u v hu hv
  exact (h.pull (Δ := Δ) e r he).entry (fun i => x (e i)) (Word.pull hg e r he)
    (hx.pull e r he) u v hu hv


end Visible
end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
