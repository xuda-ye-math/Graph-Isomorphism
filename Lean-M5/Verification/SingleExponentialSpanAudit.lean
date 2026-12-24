import Isomorphism.SingleExponential.Auxiliary.Small
import GIReduce.Auxiliary.SingleExponential.Span
import GIReduce.Auxiliary.SingleExponential.Specified
import Lean.Util.CollectAxioms

/-!
# Concrete boundary tests for corrected subspace replies

A nontrivial permutation group acts trivially on a two-dimensional
space. Its entire kernel must survive compression. The two lines in
the positive example are distinct, so the identity cannot correct
any successful representative.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialSpan
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches GI.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential

private instance prime : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3
private abbrev C := F × F
private abbrev G := Equiv.Perm (Fin 2)

private def context : Context F G C C where
  action := ⟨fun _ => LinearEquiv.refl F C, fun _ _ => ⟨1,fun _ => (one_smul F _).symm⟩⟩
  one _ := rfl
  commutes _ _ _ := rfl

private def input (xs ys : List C) : GI.Auxiliary.Input F G (Fin 2) C C where
  letters := ⟨List.finRange 2,List.nodup_finRange _,List.mem_finRange⟩
  action := MonoidHom.id _
  faithful := Function.injective_id
  gens := Finset.univ.toList
  top := by
    apply top_unique
    intro g _
    exact Subgroup.subset_closure (show g ∈ Finset.univ.toList by simp)
  D := context
  m := Module.finrank F C
  n := Module.finrank F C
  a := Module.finBasis F C
  b := Module.finBasis F C
  source := xs
  target := ys

private def job (xs ys : List C) : Job where
  p := 3
  G := G
  X := Fin 2
  C := C
  V := C
  q := input xs ys
  n := 2
  u := MonoidHom.id _
  faithful := Function.injective_id

private def u : Cˣ := ⟨(1,-1),(1,-1),by ext <;> simp,by ext <;> simp⟩
private def pos := input [1] [u.val]
private def neg := input [1] []

private theorem all_labels (g : G) : g ∈ pos.solutions := by
  refine ⟨u,?_⟩
  rw [← rowSpan_map]
  have hi : context.move g u 1 = u.val := by
    change (1 : C) * u.val = _
    exact one_mul _
  change rowSpan F (([1] : List C).map (context.move g u).toLinearMap) = rowSpan F [u.val]
  simp only [List.map_cons,List.map_nil,LinearEquiv.coe_coe,hi]

private theorem distinct_lines : u.val ∉ rowSpan F [(1 : C)] := by
  simp only [rowSpan,List.mem_singleton,Set.ofPred_eq_eq_singleton]
  rw [Submodule.mem_span_singleton]
  rintro ⟨a,ha⟩
  have h₁ : a * 1 = (1:F) := congrArg Prod.fst ha
  have h₂ : a * 1 = (-1:F) := congrArg Prod.snd ha
  exact (by decide : (1:F) ≠ -1) (h₁.symm.trans h₂)

private theorem no_label : neg.solutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨v,hv⟩ := hg
  have hm : context.move g v 1 ∈ rowSpan F ([] : List C) := by
    change context.move g v 1 ∈ rowSpan F neg.target
    rw [← hv]
    exact Submodule.mem_map.mpr ⟨1,row_mem (by change (1:C) ∈ [1];simp),rfl⟩
  have h0 : context.move g v 1 = 0 := by
    simp [rowSpan] at hm
  exact one_ne_zero ((context.move g v).injective (h0.trans (map_zero _).symm))

private theorem positive (r : Corrected pos) : ∃ a v, r.answer = some (a,v) ∧ v ≠ 1 ∧
    (∀ g : G, g ∈ answers r.forget.answer) := by
  obtain ⟨a,v,h⟩ := show ∃ a v, r.answer = some (a,v) by
    cases he : r.answer with
    | none =>
      have empty := r.none_iff.mp he
      have hi := all_labels 1
      rw [empty] at hi
      contradiction
    | some z => exact ⟨z.1,z.2,rfl⟩
  refine ⟨a,v,h,?_,fun g => ?_⟩
  · intro he
    subst v
    have hm := r.carries a 1 h
    have hi : u.val ∈ rowSpan F pos.target := row_mem (by change u.val ∈ [u.val];simp)
    rw [← hm] at hi
    obtain ⟨w,hw,eq⟩ := Submodule.mem_map.mp hi
    change w * (1 : C) = u.val at eq
    exact distinct_lines (((mul_one w).symm.trans eq) ▸ hw)
  · rw [show answers r.forget.answer = pos.solutions from r.exact]
    exact all_labels g

private theorem rejected (j : Job) (r : Corrected j.q) (h : r.answer = none) :
    j.encode r = [false] := by
  simp only [Job.encode,Job.suffix,Job.front,Corrected.forget,h]
  rfl

example : (job [1] []).encode ((job [1] []).physical scan) = [false] := by
  let j := job [1] []
  have h : (j.physical scan).answer = none :=
    (j.physical scan).none_iff.mpr no_label
  exact rejected j _ h

example : rowRank (input [] []) [] = 0 := by
  rw [rank_zero]
  simp [rowSpan]

example : rowRank neg neg.source ≠ rowRank neg neg.target := by
  change rowRank neg [1] ≠ rowRank neg []
  have h : rowRank neg [] = 0 := (rank_zero _ _).mpr (by simp [rowSpan])
  rw [h]
  intro e
  replace e := (rank_zero neg _).mp e
  have hi : (1:C) ∈ rowSpan F [(1:C)] := row_mem (by simp)
  rw [e] at hi
  simp at hi

example : ∃ a v, ((job [1] [u.val]).physical scan).answer = some (a,v) ∧ v ≠ 1 ∧
    Equiv.swap (0 : Fin 2) 1 ∈ answers ((job [1] [u.val]).physical scan).forget.answer := by
  obtain ⟨a,v,hr,hn,ha⟩ := positive ((job [1] [u.val]).physical scan)
  exact ⟨a,v,hr,hn,ha _⟩

example : Nat.card G = 2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  rfl

example : (job [] []).q.solutions = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  refine ⟨1,?_⟩
  change (rowSpan F ([] : List C)).map (context.move g 1).toLinearMap = rowSpan F []
  simp [rowSpan]

example (j : Job) : (Span.problem j.q).n = j.q.n * j.q.n := rfl

example (j : Job) : (Span.problem j.q).solutions = j.q.solutions := Span.exact j.q

example (j : Job) (c : ℕ) (h : Nat.card j.G ≤ 2 ^ (c * j.degree)) :
    Small.solve j.q j.e (2 ^ (c * j.degree)) h = j.physical scan := j.scan_eq _ h

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [`GI.Auxiliary.SingleExponential.corrected_exact,
      `GI.Auxiliary.SingleExponential.Corrected.generators,
      `GI.Auxiliary.SingleExponential.PairInput.specified_iff,
      `GI.Auxiliary.SingleExponential.Small.rejection,
      `GI.Auxiliary.SingleExponential.Span.fixed, `GI.Auxiliary.SingleExponential.Span.run,
      `GI.RAM.Auxiliary.SingleExponential.Job.scan_eq,
      `GI.RAM.Auxiliary.SingleExponential.Job.read,
      `GI.RAM.Auxiliary.SingleExponential.Access.execute] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms GI.Auxiliary.SingleExponential.Span.fixed
#print axioms GI.Auxiliary.SingleExponential.Corrected.generators
#print axioms GI.RAM.Auxiliary.SingleExponential.Access.execute

end GI.Verification.SingleExponentialSpan
