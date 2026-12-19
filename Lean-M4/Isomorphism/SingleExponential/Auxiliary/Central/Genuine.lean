import GIMachine.Auxiliary.SingleExponential.Central.Genuine
import Isomorphism.SingleExponential.Auxiliary.Central.Induction

/-!
# Genuine matrix queries

The scalar convention for the original lift is irrelevant in the tensor
product. Use the canonical lift of the requested permutation in both factors.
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

namespace Visible

variable (h : Visible Γ s)

include h

theorem originalAxes :
    Axes.Visible Γ (fun i => (s i).q.K) (fun i => Axes.fin (s i).q.x.m) :=
  ⟨h.input.native.field,h.input.native.native⟩

theorem tensor : Axes.Visible Γ (fun i => (s i).q.K) (fun i => (s i).tensor) :=
  h.originalAxes.product h.axes

theorem display (x : ∀ i, (s i).q.E)
    (hx : Word Γ (fun i => (s i).q.x.op ((s i).q.matrix (x i)))) :
    Word Γ (fun i => (Axes.fin (s i).q.x.m).encode (s i).q.K
      (Rows.display (s i).q.x.basis ((s i).q.matrix (x i)))) := by
  have : ∀ i, Nonempty (Fin (s i).q.x.m) := fun i => ⟨(s i).q.first⟩
  apply h.originalAxes.make
  intro β Δ e r he u v hu hv
  have a := h.input.pull (Δ := Δ) e r he
  have y := a.space.opEval (fun i => (s (e i)).q.matrix (x (e i))) (hx.pull e r he)
    (fun i => (s (e i)).q.x.basis (u i)) (a.native.axis u hu)
  apply (a.native.coordinate _ y v hv).congr
  exact fun i => congrArg (s (e i)).q.K.scalar (Rows.display_entry _ _ _ _).symm

variable (g : ∀ i, (s i).q.v.G) (hg : Scan.Table Γ (fun i => (s i).q.v.act (g i)))

include hg

theorem partner (hu : Word Γ (fun i => (s i).q.x.op (rowUnit ((s i).q.ρ.act (g i))))) :
    Word Γ (fun i => (s i).axes.encode (s i).q.K ((s i).partner.act (g i))) :=
  h.induced (fun i => Matrices.lift (s i).q.ρ (s i).q.one (g i)) hg hu

theorem genuine :
    Word Γ (fun i => (s i).tensor.encode (s i).q.K ((s i).genuine (g i))) := by
  have : ∀ i, Nonempty (Fin (s i).q.x.m) := fun i => ⟨(s i).q.first⟩
  let x := fun i => (s i).q.sectionAt (g i)
  have hx := h.input.choice g hg
  apply (h.axes.tensor h.originalAxes
    (fun i => Rows.display (s i).q.x.basis ((s i).q.matrix (x i)))
    (fun i => (s i).representation.ρ (x i)) (h.display x hx) (h.induced x hg hx)).congr
  exact fun i => congrArg ((s i).tensor.encode (s i).q.K) ((s i).genuine_eq (x i)).symm

end Visible
end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
