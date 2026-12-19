import GIMachine.Auxiliary.SingleExponential.Central.Slot
import Isomorphism.SingleExponential.Auxiliary.Central.Components

/-!
# The action of one local generator

A generator changes only the position of its own factor. The matrix
assembled below is the full operator on the new tensor coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central Lifts
open scoped GI.Auxiliary.SingleExponential.Central.Layer

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {u : α → Seed} (h : Visible Γ u)
    {K : α → Ground} (v : Axes.Visible Γ K (fun i => (u i).axes))

include h

include v

variable (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (t : ∀ i, (u i).layer.Points) (ht : Num Γ (fun i => (t i).val.val))
    (c : ∀ i, (K i).Fˣ) (hc : ∀ i, c i ^ 2 = 1)
    (test : Num Γ (fun i => bit (c i = 1)))

include hj ht test

theorem slotEntry (x y : ∀ i, (u i).layer.Basis)
    (hx : Num Γ (fun i => ((u i).axes.number (x i)).val))
    (hy : Num Γ (fun i => ((u i).axes.number (y i)).val)) :
    Word Γ (fun i => (K i).scalar ((u i).localMatrix (j i)
      (Block.pair (Clifford.lift (u i).layer.distinct (c i) (hc i) (t i))) (x i) (y i))) := by
  have a := Cube.component x h.letters v.size hx j hj
  have b := Cube.component y h.letters v.size hy j hj
  have p := Entry.pair v.field h.letters _ _ a b (fun i => (u i).layer.a)
    (fun i => (u i).layer.b) (Num.const _ 0) (Num.const _ 1)
    (fun i => (u i).layer.distinct) t ht c hc test
  have r := Cube.unchanged x y h.count h.letters v.size hx hy j hj
  apply (Entry.select _ r _ (fun _ => 0) p v.field.zero).congr
  exact fun i => congrArg (K i).scalar ((u i).entry _ _ _ _).symm

theorem localMatrix :
    Word Γ (fun i => (u i).axes.encode (K i) ((u i).localMatrix (j i)
      (Block.pair (Clifford.lift (u i).layer.distinct (c i) (hc i) (t i))))) := by
  apply v.make
  intro β Δ e r hr x y hx hy
  exact (h.pull e r hr).slotEntry (v.pull e r hr) (fun i => j (e i)) (hj.pull e r hr)
    (fun i => t (e i)) (ht.pull e r hr) (fun i => c (e i)) (fun i => hc (e i))
    (test.pull e r hr) x y hx hy

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
