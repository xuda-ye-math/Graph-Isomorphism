import GIMachine.First.Return.Actual

/-!
# Auditing recovery from first-coordinate generators alone

The input consists of the paired group header and a list generating
the first projection of the desired answer. No list of paired lifts
is assumed. The output still has the original order and repetitions.
-/

namespace GI.Verification.FirstReturnAudit

open GI.Graph GI.RAM GI.RAM.First

theorem lifts (w : Payload) (hf : w.FaithfulFirst)
    (qs : List (Equiv.Perm (Fin w.p)))
    (hq : listGroup qs = w.answer.map (MonoidHom.fst _ _)) :
    ∃ xs : w.Items, xs.map Prod.fst = qs ∧ listGroup xs = w.answer := by
  let f := (MonoidHom.fst _ _).comp w.answer.subtype
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (hf a.val a.property.1 b.val b.property.1 he)
  have he : listGroup qs = f.range := by
    rw [hq,show f = _ from rfl,MonoidHom.range_comp,Subgroup.subtype_range]
  obtain ⟨ys,hy⟩ := lift_exact_list f hi qs he
  refine ⟨ys.elems.map w.answer.subtype,?_,?_⟩
  · rw [List.map_map]
    exact hy
  · rw [listGroup_map,show listGroup ys.elems = ⊤ from ys.spans,Subgroup.map_top,
      Subgroup.subtype_range]

theorem projected_only (L : Lift.Solver) (slot k : ℕ) (hs : slot < k) (w : Payload)
    (hf : w.FaithfulFirst) (qs : List (Equiv.Perm (Fin w.p)))
    (hq : listGroup qs = w.answer.map (MonoidHom.fst _ _)) (hl : qs.length ≤ w.p^2)
    (s : State) (hw : s.reg slot = w.headerColumns ++ (Codec.permutation w.p).list.put qs)
    (he : ∀ i, k ≤ i → s.reg i = []) :
    ∃ (xs : w.Items) (t : ℕ), xs.map Prod.fst = qs ∧ listGroup xs = w.answer ∧
      Halts ⟨[Return.caller L slot k],s⟩ t (s.set slot (w.output xs)) ∧
      t ≤ Return.A L k * (w.encode.length+2)^Return.E L := by
  obtain ⟨xs,hp,hx⟩ := lifts w hf qs hq
  have hy : ∀ y ∈ xs, y ∈ listGroup w.body.1 := by
    intro y h
    have hm : y ∈ listGroup xs := Subgroup.subset_closure h
    rw [hx] at hm
    exact hm.1
  rw [← hp,List.length_map] at hl
  rw [← hp] at hw
  obtain ⟨t,ht,hb⟩ := Return.caller_run L slot k hs w xs hf hy hl s hw he
  exact ⟨xs,t,hp,hx,ht.halts,hb⟩

theorem actual (slot k : ℕ) (hs : slot < k) :
    ∃ (P : Program) (C : ℕ), 0 < C ∧
    ∀ (w : Payload), w.FaithfulFirst → ∀ qs : List (Equiv.Perm (Fin w.p)),
      listGroup qs = w.answer.map (MonoidHom.fst _ _) → qs.length ≤ w.p^2 →
      ∀ s : State, s.reg slot = w.headerColumns ++ (Codec.permutation w.p).list.put qs →
        (∀ i, k ≤ i → s.reg i = []) →
        ∃ (xs : w.Items) (t : ℕ), xs.map Prod.fst = qs ∧ listGroup xs = w.answer ∧
          Halts ⟨[P],s⟩ t (s.set slot (w.output xs)) ∧ t ≤ C * (w.encode.length+2)^1680 := by
  rw [← Return.power_eq]
  exact ⟨Return.finalProgram slot k,Return.coefficient k,Return.coefficient_positive k,
    fun w hf qs hq hl s hw he => projected_only Lift.solver slot k hs w hf qs hq hl s hw he⟩

#print axioms GI.RAM.First.Return.scan_run
#print axioms GI.RAM.First.Return.decode_run
#print axioms GI.RAM.First.Return.prepare_run
#print axioms GI.RAM.First.Return.block_run
#print axioms GI.RAM.First.Return.restore_run
#print axioms GI.RAM.First.Return.caller_run
#print axioms GI.Verification.FirstReturnAudit.projected_only

#print axioms GI.RAM.First.Return.final_run
#print axioms GI.Verification.FirstReturnAudit.actual

end GI.Verification.FirstReturnAudit

