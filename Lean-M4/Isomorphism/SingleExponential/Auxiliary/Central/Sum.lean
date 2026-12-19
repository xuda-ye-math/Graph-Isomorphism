import GIMachine.Auxiliary.SingleExponential.Central.Sum
import Isomorphism.SingleExponential.Auxiliary.Central.Native
import GIMachine.First.Image.Conditional

/-!
# Packing and projecting an ordered pair

These formulas split a vector by its two native dimensions. They do
not need an inverse map or a search for an independent subset.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

namespace Native.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {x y : ∀ i, Native (K i)} (h : Native.Visible Γ x) (r : Native.Visible Γ y)

theorem line (a : Nonunit.Visible Γ (fun i => (K i).e)) :
    Native.Visible Γ (fun i => (K i).line) := ⟨a,Num.const _ 1⟩

theorem out (a : Nonunit.Visible Γ (fun i => (K i).e)) (c : ∀ i, (K i).F)
    (hc : Word Γ (fun i => (K i).line.vector (c i))) :
    Word Γ (fun i => (K i).scalar (c i)) :=
  ((line a).coordinate c hc (fun _ => 0) (Num.const _ 0)).congr fun i =>
    congrArg (K i).scalar ((K i).line_coord _ _)

theorem into (a : Nonunit.Visible Γ (fun i => (K i).e)) (c : ∀ i, (K i).F)
    (hc : Word Γ (fun i => (K i).scalar (c i))) :
    Word Γ (fun i => (K i).line.vector (c i)) := by
  apply (line a).assemble
  exact (hc.liftFin (fun _ => 1)).congr fun z =>
    congrArg (K z.1).scalar ((K z.1).line_coord _ _).symm

include h

theorem reindex {β : Type} (e : β → α) : Native.Visible (Γ.reindex e) (fun i => x (e i)) :=
  h.pull e id (fun _ _ => rfl)

include r

theorem sum : Native.Visible Γ (fun i => (x i).sum (y i)) := ⟨h.field,h.native.add r.native⟩

theorem fst (v : ∀ i, (x i).V × (y i).V)
    (hv : Word Γ (fun i => ((x i).sum (y i)).vector (v i))) :
    Word Γ (fun i => (x i).vector (v i).1) := by
  let m := fun i => (x i).m
  have t := (h.sum r).liftFin m
  apply h.assemble
  apply (t.coordinate (fun z => v z.1) (hv.liftFin m)
    (fun z => z.2.castAdd (y z.1).m) (Num.finIndex Γ m)).congr
  intro z
  exact congrArg (K z.1).scalar ((x z.1).sum_left (y z.1) _ _)

theorem snd (v : ∀ i, (x i).V × (y i).V)
    (hv : Word Γ (fun i => ((x i).sum (y i)).vector (v i))) :
    Word Γ (fun i => (y i).vector (v i).2) := by
  let m := fun i => (y i).m
  have t := (h.sum r).liftFin m
  apply r.assemble
  apply (t.coordinate (fun z => v z.1) (hv.liftFin m)
    (fun z => z.2.natAdd (x z.1).m) ((h.native.liftFin m).add (Num.finIndex Γ m))).congr
  intro z
  exact congrArg (K z.1).scalar ((x z.1).sum_right (y z.1) _ _)

theorem pair (v : ∀ i, (x i).V) (w : ∀ i, (y i).V)
    (hv : Word Γ (fun i => (x i).vector (v i))) (hw : Word Γ (fun i => (y i).vector (w i))) :
    Word Γ (fun i => ((x i).sum (y i)).vector (v i,w i)) := by
  let m := fun i => (x i).m + (y i).m
  let P := fun z : Σ i, Fin (m i) => z.2.val < (x z.1).m
  have t := Num.finIndex Γ m
  have k := h.native.liftFin m
  have he : Num (Γ.bindFin m) (fun z => bit (P z)) :=
    (bit_not (bit_isZero (k.sub t))).congr fun _ =>
      congrArg bit (propext (by rw [Nat.sub_eq_zero_iff_le,not_le]))
  apply (h.sum r).assemble
  apply cases_word he
  · let f := fun z : Subtype P => z.val.1
    let j : ∀ z : Subtype P, Fin (x (f z)).m := fun z => ⟨z.val.2.val,z.property⟩
    have a := (h.liftFin m).reindex (Subtype.val (p := P))
    apply (a.coordinate (fun z => v (f z)) ((hv.liftFin m).reindex Subtype.val) j
      (t.reindex Subtype.val)).congr
    intro z
    exact congrArg (K (f z)).scalar ((x (f z)).sum_left (y (f z)) (v (f z),w (f z)) (j z)).symm
  let f := fun z : {z // ¬ P z} => z.val.1
  let j : ∀ z : {z // ¬ P z}, Fin (y (f z)).m :=
    fun z => ⟨z.val.2.val - (x (f z)).m,by
      have h₁ : (x (f z)).m ≤ z.val.2.val := Nat.le_of_not_lt z.property
      have h₂ : z.val.2.val < (x (f z)).m + (y (f z)).m := z.val.2.isLt
      omega⟩
  have a := (r.liftFin m).reindex (Subtype.val (p := fun z => ¬ P z))
  apply (a.coordinate (fun z => w (f z)) ((hw.liftFin m).reindex Subtype.val) j
    ((t.sub k).reindex Subtype.val)).congr
  intro z
  have heq : (j z).natAdd (x (f z)).m = z.val.2 :=
    Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt z.property))
  have hl := (x (f z)).sum_right (y (f z)) (v (f z),w (f z)) (j z)
  rw [heq] at hl
  exact congrArg (K (f z)).scalar hl.symm

end Native.Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
