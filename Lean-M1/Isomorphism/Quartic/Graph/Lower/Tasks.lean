import Isomorphism.Quartic.Graph.Lower.Single
import Isomorphism.First.Quartic.LowerOps.Prefix
import Isomorphism.First.Quartic.LowerOps.Size

/-!
# Ordered task list for the lower sweep

Each position consists of a parent pair and a target label. A missing
alignment reserves one empty reply per label and makes no calls.
Hence the response offsets depend only on the three loop dimensions.
-/

namespace GI.Quartic.Table.Lower.Round

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.First.Affine
open Segments

variable {r : Rates} (a : Round r) (H : Header r) (E F : ℕ)
    (b e : a.Parent) (i : a.Index)

def slot : Item :=
  match a.align b e with
  | none => none
  | some t => some (ImposeBlock.input a.j (a.terms b t.rep i),
      a.j.childPrefix H a.U a.xs a.z.conj)

def raw : a.Reply :=
  match a.align b e with
  | none => none
  | some t => (a.child b t.rep i).run a.j.g

def log : List a.Q :=
  match a.align b e with
  | none => []
  | some t => (a.trial b t.rep i).requests a.j.g

def cost : ℕ :=
  match a.align b e with
  | none => 0
  | some t => (a.trial b t.rep i).localCost a.j.g

def task : Segments.Task a.Q where
  item := a.slot H b e i
  reply := a.j.answer (a.raw b e i)
  log := a.log b e i
  fee := E + F * a.cost b e i

def tasks : List (Segments.Task a.Q) :=
  (Layer.pairs a.z.p.count).flatMap fun p =>
    (List.finRange a.z.reps.length).map (a.task H E F p.1 p.2)

def items : List Item :=
  (Layer.pairs a.z.p.count).flatMap fun p =>
    (List.finRange a.z.reps.length).map (a.slot H p.1 p.2)

theorem tasks_items : (a.tasks H E F).map Segments.Task.item = a.items H := by
  rw [tasks, List.map_flatMap, items]
  apply List.flatMap_congr
  intro p _
  rw [List.map_map]
  rfl

theorem reply_length : (a.j.answer (a.raw b e i)).length ≤ Case.budget H a.j.M := by
  have small : Compact a.j.w.p (a.raw b e i) := by
    unfold raw
    split
    · intro z hz
      contradiction
    exact a.small_child _ _ _
  exact (Nat.le_succ _).trans (a.j.answer_length H _ small)

theorem output_length (u : a.j.x.acting) :
    (ImposeBlock.output a.j (a.table b u i)).length ≤ Case.budget H a.j.M := by
  have h := a.j.input_length H a.U a.xs a.z.conj (a.table b u i)
    a.fits.tail a.labels_bound (a.small_table b u i)
  rw [← a.j.childPrefix_eq, List.length_append] at h
  omega

variable {deg k : ℕ} (I : ImposeBlock deg k r) {C : Control.Code} {N : ℕ}

theorem valid (bound : Case.budget H a.j.M ≤ N) (size : I.A * a.j.N ^ I.b ≤ E)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    Segments.Valid deg k I.code a.j C N (a.task H E F b e i) := by
  simp only [Segments.Valid, task, slot, raw, log, cost]
  cases a.align b e with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    refine ⟨ImposeBlock.output a.j (a.table b t.rep i),
      (a.impose b t.rep i).requests a.j.g, (a.child b t.rep i).requests a.j.g,
      I.A * a.j.N ^ I.b, F * ((a.child b t.rep i).localCost a.j.g + 1),
      a.trial_log _ _ _, Nat.add_le_add size (Nat.mul_le_mul_left _ (a.trial_fee _ _ _)),
      (a.output_length H b i t.rep).trans bound, ?_, ?_⟩
    · exact I.run a.j _ a.z.L.positive a.labels_bound (a.triple _ _ _) (a.small_terms _ _ _)
    intro s ready
    change Control.Moves _ _ _ (s.set 0 (a.j.childPrefix H a.U a.xs a.z.conj ++
      ImposeBlock.output a.j (a.table b t.rep i))) _ _ _
    rw [a.j.childPrefix_eq]
    intro _ _ _ next
    exact tail a.z.conj a.conj_kernel _ a.z.L.positive a.labels_bound
      (a.small_table _ _ _) s ready next

theorem tasks_valid (bound : Case.budget H a.j.M ≤ N) (size : I.A * a.j.N ^ I.b ≤ E)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    ∀ t ∈ a.tasks H E F, Segments.Valid deg k I.code a.j C N t := by
  intro t ht
  obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
  exact a.valid H E F _ _ l I bound size tail

end GI.Quartic.Table.Lower.Round
