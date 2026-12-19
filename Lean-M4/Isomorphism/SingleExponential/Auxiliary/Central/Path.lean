import GIMachine.Auxiliary.SingleExponential.Central.Buffer
import Isomorphism.SingleExponential.Auxiliary.Central.Display

/-!
# Computing the frame at any requested depth

Each step queries the actual current generators to recognize the
trivial group. Otherwise the complement routine computes the next
frame in the original permutation domain.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Quartic.LabelScheme

namespace Node.Ready

variable {α : Type} {Γ : Formula.Context α} {p : α → Node} (h : Ready Γ p)

include h

theorem reindex {β : Type} (e : β → α) : Ready (Γ.reindex e) (fun i => p (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem terminal : Num Γ (fun i => bit (Subsingleton (p i).v.G)) := by
  let n := fun i => (p i).s.length
  have s := Atom.Probe.read (fun i => (p i).v) (fun i => (p i).s) h.degree h.roots
  have d := h.degree.liftFin n
  have t := bit_isZero (s.distance_num (Scan.Table.identity d) d)
  have l := Atom.Probe.length (fun i => (p i).v) (fun i => (p i).s) h.roots
  apply (bit_forall (q := fun i j => (p i).v.act ((p i).s.get j) = 1) l
    (t.congr fun _ => congrArg bit (propext (Scan.distance_eq _ _)))).congr
  exact fun i => congrArg bit (propext (p i).terminal)

theorem step : Word Γ (fun i => (p i).step.wire) := by
  apply cases_word h.terminal
  · let e := @Subtype.val α (fun i => Subsingleton (p i).v.G)
    apply (Word.reindex (f := fun i => (p i).wire) h.roots e).congr
    intro i
    rw [step_unit _ i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬Subsingleton (p i).v.G)
  let b : {i // ¬Subsingleton (p i).v.G} → Branch :=
    fun i => ⟨p i.val,not_subsingleton_iff_nontrivial.mp i.property⟩
  have hx := Branch.next (b := b) (h.reindex e)
  exact Word.congr hx.roots fun i => congrArg Node.wire (step_branch (b i)).symm

theorem restore (n : α → ℕ) (hw : Word Γ (fun i => ((p i).path (n i)).wire)) :
    Ready Γ (fun i => (p i).path (n i)) := by
  refine ⟨?_,h.cap.congr (fun i => congrArg (2 ^ ·) ((p i).path_degree (n i)).symm),hw⟩
  have he : (fun i => ((p i).path (n i)).q) = (fun i => (p i).q) :=
    funext fun i => (p i).path_input _
  rw [he]
  exact h.input

theorem frameRoom : Num Γ (fun i => (p i).frameRoom) :=
  Atom.Probe.space_num h.degree (First.Affine.Chart.Locate.power h.degree 2)

theorem path (n : α → ℕ) (hn : Num Γ n) : Ready Γ (fun i => (p i).path (n i)) := by
  let w := fun i j => ((p i).path j).wire
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have a : Ready Δ (fun z => p z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have r := a.restore Prod.snd (Word.input Δ none)
  exact h.restore n (Word.iterate (v := w) h.roots hn r.step h.frameRoom
    (fun i j _ => (p i).wire_length j))

end Node.Ready

end GI.RAM.Auxiliary.SingleExponential.Lifts
