import GIMachine.Auxiliary.SingleExponential.Central.Local
import Isomorphism.SingleExponential.Auxiliary.Central.Slot
import Isomorphism.SingleExponential.Auxiliary.Central.Tags

/-!
# Access to a subgroup frame

The variable part of the frame is just its short list of permutation
tables. All other data needed on descent are inherited from the root.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open scoped commutatorElement

open First.Quartic.Inflation.Affine.ShortDomain

namespace Node

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

structure Ready (Γ : Formula.Context α) (p : α → Node) : Prop where
  input : Input.Ready Γ (fun i => (p i).q)
  cap : Num Γ (fun i => 2 ^ (p i).v.n)
  roots : PermList Γ (fun i => (p i).points)

namespace Ready

variable {p : α → Node} (h : Ready Γ p)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Ready Δ (fun i => p (e i)) :=
  ⟨h.input.pull e r hr,h.cap.pull e r hr,Word.pull h.roots e r hr⟩

theorem liftFin (n : α → ℕ) : Ready (Γ.bindFin n) (fun z => p z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem degree : Num Γ (fun i => (p i).v.n) :=
  h.input.degree.congr fun i => (p i).degree.symm

theorem original (g : ∀ i, (p i).v.G) (hg : Scan.Table Γ (fun i => (p i).v.act (g i))) :
    Word Γ (fun i => (p i).q.x.op ((p i).q.choice.matrix ((p i).f (g i)))) :=
  h.input.choice _ (Word.congr hg (fun i => (p i).same (g i)))

end Ready

namespace Branch

variable {b : α → Branch} (h : Ready Γ (fun i => (b i).p))
include h

theorem layer : Layers.Visible Γ (fun i => (b i).u) := ⟨h.degree,h.roots⟩

theorem next : Ready Γ (fun i => (b i).child) :=
  ⟨h.input,h.cap,(layer h).short⟩

theorem axes : Axes.Visible Γ (fun i => (b i).p.q.K) (fun i => (b i).u.axes) :=
  ⟨h.input.native.field,(layer h).tensorSize h.cap⟩

theorem common : Scan.Table Γ (fun i => Equiv.swap (b i).L.a (b i).L.b) :=
  swap _ _ (layer h).letters (Num.const _ 0) (Num.const _ 1)

variable (t : ∀ i, (b i).L.Points) (ht : Num Γ (fun i => (t i).val.val))
include ht

theorem cycleTable : Scan.Table Γ (fun i => (cycle (b i).L.distinct (t i)).val) :=
  (common h).mul (swap (fun i => (b i).L.b) (fun i => (t i).val) (layer h).letters
    (Num.const _ 1) ht) (layer h).letters

theorem doubleTable :
    Scan.Table Γ (fun i => (((b i).spare (t i)).double (b i).L.distinct).val) := by
  have l : Num Γ (fun i => ((b i).spare (t i)).left.val.val) := by
    apply (ht.iteEq (Num.const _ 2) (Num.const _ 3) (Num.const _ 2)).congr
    intro i
    simp only [spare]
    split <;> rfl
  have r : Num Γ (fun i => ((b i).spare (t i)).right.val.val) := by
    apply (ht.iteEq (Num.const _ 4) (Num.const _ 5) (Num.const _ 4)).congr
    intro i
    simp only [spare]
    split <;> rfl
  exact (common h).mul (swap _ _ (layer h).letters l r) (layer h).letters

theorem generator (j : ∀ i, (b i).u.Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (b i).p.v.act ((b i).L.generator (j i) (t i))) :=
  (layer h).embed j hj _ (cycleTable h t ht)

end Branch
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
