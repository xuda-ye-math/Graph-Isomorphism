import GIMachine.Auxiliary.SingleExponential.Central.Components
import Isomorphism.SingleExponential.Auxiliary.Central.Projection
import Isomorphism.SingleExponential.Auxiliary.Central.Tensor
import GIMachine.First.Affine.Chart.Locate.Order

/-!
# Visible permutation and local action on the tensor basis

Addressing a tensor coordinate needs the tuple size, the visible
number of natural letters, and an index returned by the orbit routine.
No enumeration of the alternating group occurs here.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central Lifts
open scoped GI.Auxiliary.SingleExponential.Central.Layer

open First.Quartic.LabelScheme
open GI.RAM.Quartic

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {u : α → Seed} (h : Visible Γ u)
    {K : α → Ground} (v : Axes.Visible Γ K (fun i => (u i).axes))

include h

theorem tensorSize (hb : Num Γ (fun i => 2 ^ (u i).v.n)) :
    Num Γ (fun i => (u i).axes.size) :=
  First.Quartic.Terminal.twoPow (h.count.mul (h.letters.add (Num.const _ 1)))
    (First.Affine.Chart.Locate.power hb 256) (fun i => (u i).cap)

theorem neutral (k : ∀ i, (u i).layer.K)
    (hk : Scan.Table Γ (fun i => (u i).v.act (k i).val))
    (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((u i).layer.mode (k i) (j i) = 1)) :=
  (bit_isZero ((h.permutation _ hk j hj).distance_num (Scan.Table.identity h.letters)
    h.letters)).congr fun i => congrArg bit
      (propext ((Scan.distance_eq _ _).trans ((u i).neutral _ _)))

include v

theorem motionTest (k : ∀ i, (u i).layer.K)
    (hk : Scan.Table Γ (fun i => (u i).v.act (k i).val))
    (x y : ∀ i, (u i).layer.Basis)
    (hx : Num Γ (fun i => ((u i).axes.number (x i)).val))
    (hy : Num Γ (fun i => ((u i).axes.number (y i)).val)) :
    Num Γ (fun i => bit (x i = (u i).layer.motion (k i) (y i))) := by
  let m := fun i => (u i).reps.length
  let n := fun i => (u i).n
  have f := h.liftFin m
  have j := Num.finIndex Γ m
  have p := f.destination (fun z => (k z.1).val) (hk.liftFin m) Sigma.snd j
  have a := Cube.component (m := fun z => m z.1) (n := fun z => n z.1) (Γ := Γ.bindFin m)
    (fun z => x z.1) f.letters (v.size.liftFin m) (hx.liftFin m)
    (fun z => (u z.1).route (k z.1).val z.2) p
  have b := Cube.component (m := fun z => m z.1) (n := fun z => n z.1) (Γ := Γ.bindFin m)
    (fun z => y z.1) f.letters (v.size.liftFin m) (hy.liftFin m) Sigma.snd j
  have t := f.neutral (fun z => k z.1) (hk.liftFin m) Sigma.snd j
  have q := a.same (b.turn _ t) f.letters
  apply (bit_forall (q := fun i j =>
    x i ((u i).route (k i).val j) = turning ((u i).layer.mode (k i) j) (y i j)) h.count q).congr
  exact fun i => congrArg bit (propext ((u i).moving _ _ _).symm)

theorem motion (k : ∀ i, (u i).layer.K)
    (hk : Scan.Table Γ (fun i => (u i).v.act (k i).val)) :
    Word Γ (fun i => (u i).axes.encode (K i) ((u i).layer.permutation (K i).F (k i))) := by
  apply v.make
  intro β Δ e r hr x y hx hy
  have p := h.pull e r hr
  have q := v.pull e r hr
  have t := p.motionTest q (fun i => k (e i)) (Word.pull hk e r hr) x y hx hy
  let P := fun i => x i = (u (e i)).turn (k (e i)) (y i)
  apply (Entry.select P t (fun _ => 1) (fun _ => 0) q.field.one q.field.zero).congr
  intro i
  exact congrArg (K (e i)).scalar ((u (e i)).motion_value _ _ _ _).symm

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
