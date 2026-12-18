import Isomorphism.First.Quartic.LowerOps.Input
import GIMachine.First.Quartic.LowerOps.Grid
import Isomorphism.First.Quartic.Impose.Interface
import Isomorphism.First.Caller.Stage.Encoding

/-!
# Recursive packets and completed trial streams

A returned grid already includes its inner row lengths. The caller adds
the outer dimension exactly once. A completed list of trials is read
in the order of its transversal and merged in the original scope.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps

open GI.Tables GI.Tables.Fixed GI.Quartic.Table.Lower
open GI.RAM GI.RAM.Formula
open GI.RAM.First.Quartic.LowerOps (Data)

variable {r : Rates} {α : Type} {Γ : Context α} {m : α → ℕ} (j : α → Case r)

theorem packet_word (σ : ∀ i, (j i).Action (m i)) (c : ∀ i, (j i).Grid (m i))
    (hh : Word Γ (fun i => header (j i).x.scope.base (σ i)))
    (hm : Num Γ m) (hw : Word Γ (fun i => ImposeBlock.output (j i) (c i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (σ i) (c i)).encode) :=
  ((hh.append hm.put).append hw).congr (fun i =>
    Traversal.packet_eq (j i).x.scope.base (σ i) (c i))

section

variable {j} {n : α → ℕ} {B U : ∀ i, Node (j i).image}
    {h : ∀ i, ChiefStep (B i).group (U i).group}
    {hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14}
    {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (d : Data Γ (fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)))

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

include d

theorem parent_packet (w : ∀ i, (j i).Grid (J i).p.count)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (J i).p.action (w i)).encode) :=
  packet_word j (fun i => (J i).p.action) w d.parentHeader d.parents hw

theorem conj_packet (w : ∀ i, (j i).Grid (J i).reps.length)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (packet (j i).x.scope.base (J i).conj (w i)).encode) :=
  packet_word j (fun i => (J i).conj) w d.conjHeader d.count hw

end

abbrev Branch (x : Case r) (m : ℕ) :=
  Fin m → Cmd x.extended x.Inner x.t (Answer x.x.acting)

def stream (x : Case r) {m : ℕ} (call : Branch x m) :=
  (List.finRange m).flatMap fun i => x.answer ((call i).run x.g)

private theorem result (x : Case r) {m : ℕ} (call : Branch x m) :
    (x.scope.gather call).run x.g = shrink x.scope.base
      (GeneratorCoset.merge (List.ofFn fun i => (call i).run x.g)) := by
  rw [Scope.gather, Query.run, Query.run_bind, Query.run]
  have he : (Tables.Collect.fill none call (List.finRange m)).run x.g =
      fun i => (call i).run x.g := by
    funext i
    exact Tables.Collect.at_index none call x.g _ (List.mem_finRange i)
  rw [he]

theorem gather_word (call : ∀ i, Branch (j i) (m i))
    (hp : Num Γ (fun i => (j i).w.p)) (hm : Num Γ m)
    (hw : Word Γ (fun i => stream (j i) (call i))) :
    Word Γ (fun i => (j i).answer (((j i).scope.gather (call i)).run (j i).g)) := by
  let l := fun i => List.ofFn fun k => (call i k).run (j i).g
  let t := fun i => First.Listed.Merge.Job.ofInput (j i).scope.base (l i)
  have hs : Word Γ (fun i => First.Listed.Merge.stream (j i).scope.base (l i)) := by
    apply (hm.put.append hw).congr
    intro i
    rw [First.Listed.Merge.stream_eq]
    unfold l
    rw [List.length_ofFn, List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hin : Word Γ (fun i => (t i).query) := hp.put.append hs
  have out : Word Γ (fun i => (t i).answer) :=
    hin.letWord (First.Listed.Merge.Job.answer_word.pull t (fun _ => none) (fun _ _ => rfl))
  apply out.congr
  intro i
  unfold t
  rw [First.Listed.Merge.Job.answer_eq, result]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps
