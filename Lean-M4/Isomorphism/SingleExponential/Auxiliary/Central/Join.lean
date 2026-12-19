import GIMachine.Auxiliary.SingleExponential.Central.Join
import Isomorphism.SingleExponential.Auxiliary.Central.Local

/-!
# The paired generator labels on return from a complement

A local matrix is tensored with the identity. A complement matrix is
tensored with its permutation action. Each result carries its original
matrix and the new matrix on the same displayed lift.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Labels

namespace Node

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

structure Computed (Γ : Formula.Context α) {p : α → Node} (r : ∀ i, (p i).Reply) : Prop where
  table : Table.Visible Γ (fun i => (r i).table)
  labels : Evaluate.Tagged Γ (fun i => (r i).table.model) (fun i => (p i).s)

namespace Computed

variable {p : α → Node} {r : ∀ i, (p i).Reply} (h : Computed Γ r)

include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (hk : ∀ a i, Δ.val (k a) i = Γ.val a (e i)) :
    Computed Δ (p := fun i => p (e i)) (fun i => r (e i)) :=
  ⟨h.table.pull e k hk,h.labels.pull e k hk⟩

theorem liftFin (m : α → ℕ) :
    Computed (Γ.bindFin m) (p := fun z => p z.1) (fun z => r z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Computed

namespace Branch

variable {b : α → Branch} (h : Ready Γ (fun i => (b i).p))
    {r : ∀ i, (b i).child.Reply} (hr : Computed Γ (p := fun i => (b i).child) r)
include h hr

theorem joined : Table.Visible Γ (fun i => ((b i).join (r i)).table) :=
  ⟨h.input.native,h.degree,(axes h).size.mul hr.table.size⟩

theorem localTag (j : ∀ i, (b i).u.Index) (hj : Num Γ (fun i => (j i).val))
    (t : ∀ i, (b i).L.Points) (ht : Num Γ (fun i => (t i).val.val)) :
    Word Γ (fun i => ((b i).join (r i)).table.tag ((b i).L.generator (j i) (t i))) := by
  let A := fun i => (b i).u.localMatrix (j i) (((b i).factor (j i)).doubled (t i))
  have ha := doubled h j hj t ht
  have v := hr.table.axes
  exact (joined h hr).normalize _ (fun i => ((b i).factor (j i)).x (t i))
    (fun i => (b i).placed (r i) (j i) (t i)) (fun i => (b i).on_factor _ _ _)
    (normalizedMatrix h j hj t ht) (v.tensor (axes h) A (fun _ => 1) ha v.one)

theorem complementTag (k : ∀ i, (b i).L.K)
    (hk : Scan.Table Γ (fun i => (b i).p.v.act (k i).val))
    (ht : Word Γ (fun i => (r i).table.tag (k i))) :
    Word Γ (fun i => ((b i).join (r i)).table.tag (k i).val) := by
  have a := (layer h).motion (axes h) k hk
  have v := hr.table.axes
  have ⟨h₁,h₂⟩ := readPair ht
  have y := v.tensor (axes h) (fun i => (b i).motion (k i))
    (fun i => (r i).table.small (k i)) a h₂
  exact (joined h hr).normalize _ (fun i => (r i).table.point (k i))
    (fun i => (b i).moving (r i) (k i)) (fun i => (b i).on_complement _ _) h₁ y

end Branch
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
