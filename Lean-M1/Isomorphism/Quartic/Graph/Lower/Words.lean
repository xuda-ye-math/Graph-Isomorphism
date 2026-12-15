import Isomorphism.Quartic.Graph.Lower.Ledger
import Isomorphism.First.Quartic.LowerOps.Trial

/-!
# Data for the next control segment

The source table remains on the queue until all the replies have
arrived. On return we recompute the alignments, shift the successful
answers and merge them in transversal order.
-/

namespace GI.Quartic.Table.Lower.Round

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps (stream gather_word)
open GI.RAM.First.Quartic.LowerOps (flat grid)

variable {r : Rates}

section

variable (a : Round r) (H : Header r)

def waiting := Control.middle (Segments.state (a.input H) (a.items H) [])
def returned := Driver.frame (a.input H) ++ replies a.j a.raw
def continueAt := a.j.input H a.U a.xs a.z.p.action a.parents

def pending (b e : a.Parent) :=
  (List.finRange a.z.reps.length).flatMap (fun i => Segments.item (a.slot H b e i))

theorem items_eq : (a.items H).flatMap Segments.item =
    (List.finRange a.z.p.count).flatMap fun b =>
      (List.finRange a.z.p.count).flatMap (a.pending H b) := by
  simp only [items, Layer.pairs, List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

theorem parent_none (b e : a.Parent) (ht : a.align b e = none) :
    a.parents b e = none := by
  unfold align at ht
  rw [parent_entry, cell, OrbitLayer.align, Query.run, ht]
  rfl

theorem parent_some (b e : a.Parent) (t : GeneratorCoset a.j.x.acting)
    (ht : a.align b e = some t) :
    a.parents b e = (a.pair b t.rep).run a.j.g := by
  unfold align at ht
  rw [parent_entry, cell, OrbitLayer.align, Query.run, ht]

end

variable {α : Type} {Γ : Context α} {H : Header r} (x : α → Round r)
    (src : Word Γ (fun i => (x i).input H))
    {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    {t : ∀ i, GeneratorCoset (x i).j.x.acting}
    (ht : ∀ i, (x i).align (a i) (b i) = some (t i))

include src ha hb ht

theorem slot_some {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Segments.item ((x i).slot H (a i) (b i) (k i))) := by
  have w := TrialWords.trial x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk
  have v := (TrialWords.parsed x src).conjPrefix
    (fun i => (x i).chief) (fun i => (x i).small)
  refine ((Word.bit Γ true).append ((Word.bit Γ true).append
    ((Fields.frame_word w).append (Fields.frame_word v)))).congr ?_
  intro i
  rw [slot, ht i]
  rfl

variable (ys : Word Γ (fun i => replies (x i).j (x i).raw))
include ys

theorem shifted {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).j.answer (((x i).trial (a i) (t i).rep (k i)).run (x i).j.g)) := by
  have d := TrialWords.data x src
  have y := reply_word (fun i => (x i).j) (fun i => (x i).raw)
    (a := a) (b := b) (k := k) d.size d.parents d.count ha hb hk ys
  apply TrialWords.shift x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk
  exact y.congr (fun i => by rw [raw, ht i])

theorem shifted_stream :
    Word Γ (fun i => stream (x i).j ((x i).trial (a i) (t i).rep)) := by
  let n := fun i => (x i).z.reps.length
  have d := TrialWords.data x src
  apply flat (n := n) d.count (fun i l =>
    (x i).j.answer (((x i).trial (a i) (t i).rep l).run (x i).j.g))
  exact shifted (H := H) (Γ := Γ.bindFin n) (fun i => x i.1) (src.liftFin n)
    (a := fun i => a i.1) (b := fun i => b i.1) (t := fun i => t i.1) (k := fun i => i.2)
    (ha.liftFin n) (hb.liftFin n) (fun i => ht i.1) (ys.liftFin n) (Num.finIndex Γ n)

theorem recovered : Word Γ (fun i => (x i).j.answer ((x i).parents (a i) (b i))) := by
  have d := TrialWords.data x src
  have hw := shifted_stream x src (a := a) (b := b) (t := t) ha hb ht ys
  have out := gather_word (m := fun i => (x i).z.reps.length) (fun i => (x i).j)
    (fun i => (x i).trial (a i) (t i).rep) d.size d.count hw
  exact out.congr fun i => congrArg (x i).j.answer ((x i).parent_some _ _ _ (ht i)).symm

end GI.Quartic.Table.Lower.Round
