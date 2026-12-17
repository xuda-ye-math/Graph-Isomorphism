import Isomorphism.Quartic.Graph.Lower.Words
import Isomorphism.First.Quartic.LowerOps.Branch

/-!
# Compiling the two ordinary programs for a chief stage

The outward program writes all the jobs in row-major order.
The return program reads their replies and produces the tagged
parent packet. Both are compiled from single-input formulas.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Tables
open GI.RAM.First.Quartic.LowerOps (flat grid)

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    (x : α → Round r) (src : Word Γ (fun i => (x i).input H))

section

variable {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include src ha hb

theorem slot_word {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Segments.item ((x i).slot H (a i) (b i) (k i))) := by
  refine TrialWords.branch x src (a := a) (b := b) (v := [true,false])
    (y := fun i => ones (k i).val) ha hb hk ?_ ?_
  · intro i h
    rw [slot, h]
    rfl
  intro β Δ u t w h₁ h₂ h₃ h
  exact slot_some (fun l => x (u l)) w (a := fun l => a (u l)) (b := fun l => b (u l))
    (t := t) (k := fun l => k (u l)) h₁ h₂ h h₃

theorem pending_word : Word Γ (fun i => (x i).pending H (a i) (b i)) := by
  let n := fun i => (x i).z.reps.length
  exact flat (TrialWords.data x src).count
    (fun i l => Segments.item ((x i).slot H (a i) (b i) l))
    (slot_word (H := H) (Γ := Γ.bindFin n) (fun i => x i.1) (src.liftFin n)
      (a := fun i => a i.1) (b := fun i => b i.1) (k := fun i => i.2)
      (ha.liftFin n) (hb.liftFin n) (Num.finIndex Γ n))

theorem parent_word (ys : Word Γ (fun i => replies (x i).j (x i).raw)) :
    Word Γ (fun i => (x i).j.answer ((x i).parents (a i) (b i))) := by
  refine TrialWords.branch x src (a := a) (b := b) (v := [false]) ha hb ys ?_ ?_
  · intro i h
    rw [parent_none _ _ _ h]
    rfl
  intro β Δ u t w h₁ h₂ h₃ h
  exact recovered (fun l => x (u l)) w (a := fun l => a (u l)) (b := fun l => b (u l))
    (t := t) h₁ h₂ h h₃

end

include src in
theorem items_word : Word Γ (fun i => ((x i).items H).flatMap Segments.item) := by
  let m := fun i => (x i).z.p.count
  let n := fun i : Σ i, Fin (m i) => m i.1
  have hm := (TrialWords.data x src).parents
  have h := pending_word (H := H) (Γ := (Γ.bindFin m).bindFin n) (fun i => x i.1.1) ((src.liftFin m).liftFin n)
    (a := fun i => i.1.2) (b := fun i => i.2)
    ((Num.finIndex Γ m).liftFin n) (Num.finIndex (Γ.bindFin m) n)
  have row := flat (hm.liftFin m) (fun i => (x i.1).pending H i.2) h
  exact (flat hm (fun i b => (List.finRange (m i)).flatMap ((x i).pending H b)) row).congr
    fun i => ((x i).items_eq H).symm

include src in
theorem waiting_word : Word Γ (fun i => (x i).waiting H) :=
  tagged_word ((items_word x src).append ((Word.bit Γ false).append
    ((Fields.frame_word src).append (Word.const _ [])))) false true

theorem continue_word (hw : Word Γ (fun i => (x i).returned H)) :
    Word Γ (fun i => (x i).continueAt H) := by
  obtain ⟨src, ys⟩ := Fields.split (w := fun i => (x i).input H)
    (tail := fun i => replies (x i).j (x i).raw) hw
  let m := fun i => (x i).z.p.count
  let n := fun i : Σ i, Fin (m i) => m i.1
  have hm := (TrialWords.data x src).parents
  have h := parent_word (H := H) (Γ := (Γ.bindFin m).bindFin n) (fun i => x i.1.1) ((src.liftFin m).liftFin n)
    (a := fun i => i.1.2) (b := fun i => i.2)
    ((Num.finIndex Γ m).liftFin n) (Num.finIndex (Γ.bindFin m) n) ((ys.liftFin m).liftFin n)
  have g := grid hm (fun i b e => (x i).j.answer ((x i).parents b e)) h
  exact (TrialWords.parsed x src).parent (fun i => (x i).chief)
    (fun i => (x i).small) (fun i => (x i).parents) g

def start (H : Header r) : Level.Routine (fun a : Round r => a.input H) (fun a => a.waiting H) :=
  Level.compile (waiting_word id (H := H) (Restrict.input _))

def finish (H : Header r) :
    Level.Routine (fun a : Round r => a.returned H) (fun a => a.continueAt H) :=
  Level.compile (continue_word id (H := H) (Restrict.input _))

end GI.Quartic.Table.Lower.Round
