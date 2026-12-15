import GIReduce.Table.Fixed.Estimates.Radical.Faithful

/-!
# Exact enumeration of the minimal normal subgroups of the quotient

Every missing minimal normal subgroup would centralize every selected
column and thus lie in the common kernel. Repeated columns are also
impossible, since each selected column is nonabelian.
-/

namespace GI.Tables.Fixed.Radical.Done

open GI.ChiefStep

variable {d k a : ℕ} {x : ImageTask d k} (z : Done x a)

def minimal (j : Fin z.columns.length) : RadicalFree.minima (x.P ⧸ z.base.group) :=
  let c := z.columns.get j
  ⟨sectionGroup z.base.group c.upper.group,section_normal,c.step.chief.section_minimal⟩

theorem unique : Function.Injective z.minimal := by
  intro i j he
  by_contra hne
  have h := z.toState.commutes i j hne
  have hf : sectionGroup z.base.group (z.columns.get i).upper.group =
      sectionGroup z.base.group (z.columns.get j).upper.group := congrArg Subtype.val he
  rw [hf] at h
  exact (z.columns.get j).step.nonabelian (Subgroup.le_centralizer_iff_isMulCommutative.mp h)

theorem complete : Function.Surjective z.minimal := by
  intro M
  by_contra! he
  have hm := RadicalFree.minimal M
  apply hm.nontrivial
  apply bot_unique
  intro y hy
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective z.base.group y
  apply Subgroup.mem_bot.mpr
  apply (QuotientGroup.eq_one_iff _).mpr
  apply z.finished
  apply (z.exact _).mpr
  intro c hc
  obtain ⟨i,rfl⟩ := List.get_of_mem hc
  exact (hm.distinct_centralize (RadicalFree.minimal (z.minimal i))
    (fun h => he i (Subtype.ext h.symm))) hy

theorem enumerates : Function.Bijective z.minimal := ⟨z.unique,z.complete⟩

end GI.Tables.Fixed.Radical.Done
