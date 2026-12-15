import GIMachine.First.Atom.Pointwise.Domain
import GIMachine.First.Maximal.Domain

/-!
# Pointwise machine checks

Keep membership in the supplied subgroup explicit, even when the input
does not generate the full group. Check the original degree bound after
projection and compression. Exercise repeated points and generators in
the visible test without assuming the base is irredundant.
-/

namespace GI.Verification.FirstPointwiseAudit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom GI.Service

section Semantics

variable (v : View) (s : List v.G)

theorem block_result (P : Partition v.D) :
    ((P.kernel s).map v.act).length ≤ v.n ^ 2 ∧
      ∀ g, g ∈ listGroup (P.kernel s) ↔
        g ∈ listGroup s ∧ ∀ x, P.r (v.D.ρ.act x g) x := by
  constructor
  · rw [List.length_map, ← v.size]
    exact P.kernel_length s
  intro g
  rw [Partition.kernel, v.D.reduce_eq, RightAction.kernelList_correct _ _ _ _ _ P.covers
    (v.D.ρ.sum_base_of_faithful _ _ _ v.D.covers v.D.faithful _), Subgroup.mem_inf,
    Partition.action, RightAction.block_kernel]

theorem fixed_result (p : v.X → Prop) [DecidablePred p] :
    ((v.D.fixedPart s p).map v.act).length ≤ v.n ^ 2 ∧
      ∀ g, g ∈ listGroup (v.D.fixedPart s p) ↔
        g ∈ listGroup s ∧ ∀ x, p x → v.D.ρ.act x g = x := by
  constructor
  · rw [List.length_map, ← v.size]
    exact v.D.reduce_bound _
  intro g
  rw [Domain.fixedPart, v.D.reduce_eq, v.D.pointwise_iff]
  simp [v.D.covers]

end Semantics

section Formulas

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Word Γ (fun a => (Codec.permutation (v a).n).list.put ((s a).map (v a).act)))

include hn hs

theorem computed_kernel [∀ a, Nontrivial (v a).X] (h : ∀ a, listGroup (s a) = ⊤) :
    Word Γ (fun a =>
      let D := (v a).D
      let P := D.blocks (s a) (h a)
      let raw := Sift.fastPointwise (D.ρ.sum P.action) (P.points.map Sum.inr)
        (D.points.map Sum.inl) (s a)
      (Codec.permutation (v a).n).list.put (compressGenerators (raw.map (v a).act))) := by
  obtain ⟨hm, hp⟩ := Atom.Maximal.compute v s h hn hs
  have hk := Pointwise.kernel v s (fun a => (v a).D.blocks (s a) (h a)) hn hs hm hp
  exact Word.congr hk (fun a => congrArg (Codec.permutation _).list.put ((v a).reduce _))

theorem computed_stabilizer (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun x => GI.Graph.bit (p a x)))) :
    Word Γ (fun a =>
      let D := (v a).D
      let xs := D.points.filter fun x => decide (p a x)
      let raw := Sift.fixMany D.ρ xs (Sift.strongList D.ρ (xs ++ D.points) (s a))
      (Codec.permutation (v a).n).list.put (compressGenerators (raw.map (v a).act))) :=
  Word.congr (Pointwise.fixedPart v s p hn hs hp)
    (fun a => congrArg (Codec.permutation _).list.put ((v a).reduce _))

end Formulas

section Boundaries

open Pointwise

theorem degree_zero (l : List (Equiv.Perm (Fin 0))) :
    l.filter (fun g => decide (misses [] g = 0)) = l := by
  simp [misses_zero]

def move : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def stay : Equiv.Perm (Fin 3) := Equiv.swap 1 2

set_option maxRecDepth 4096 in
theorem repeated : misses [0,2,0] move = 2 ∧
    [move,stay,1,move,stay].filter (fun g => decide (misses [0,0] g = 0)) = [stay,1,stay] := by
  exact ⟨by decide, by rfl⟩

end Boundaries

#print axioms Pointwise.select
#print axioms Pointwise.selectFixed
#print axioms Pointwise.fixMany
#print axioms Pointwise.fixing
#print axioms Pointwise.get_num
#print axioms Pointwise.take_word
#print axioms Pointwise.drop_word
#print axioms Pointwise.joined
#print axioms Pointwise.join_list
#print axioms Pointwise.left_list
#print axioms Pointwise.marked
#print axioms Pointwise.other_points
#print axioms Pointwise.original_points
#print axioms Pointwise.fastPointwise
#print axioms Pointwise.kernelList
#print axioms Pointwise.kernel
#print axioms Pointwise.fixedPart
#print axioms computed_kernel
#print axioms computed_stabilizer
#print axioms block_result
#print axioms fixed_result
#print axioms degree_zero
#print axioms repeated

end GI.Verification.FirstPointwiseAudit
