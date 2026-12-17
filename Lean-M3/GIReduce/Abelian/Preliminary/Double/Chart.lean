import GIReduce.Abelian.Preliminary.Double.Carrier
import GIReduce.Abelian.Preliminary.Cover.Chart

/-!
# Doubling a chart without doubling the top

The two copies are numbered on disjoint copies of the old chart.
The new rows and the denominator list are computed without inspecting
the denotation map.
-/

namespace GI.Abelian.Preliminary.Double

open GI.Faithful GI.Faithful.Linked.Presented.Side GI.Service Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq Q]
    {n : ℕ} (C : Cover.Chart H Q I n)

def action : Fiber C.top →* Perm (n+n) :=
  (productAction C.view.ρ.toPerm C.view.ρ.toPerm).comp (Fiber C.top).subtype

def view : Domain (Fiber C.top) (Fin (n+n)) where
  ρ := RightAction.ofPerm (action C)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact (productAction_injective _ _ C.view.faithful C.view.faithful).comp
      (Fiber C.top).subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def clip (b : I ⊕ I → Bool) (x : Fiber C.top) :=
  enter C.top (C.clip (b ∘ Sum.inl) x.val.1,C.clip (b ∘ Sum.inr) x.val.2)

def chart : Cover.Chart (Fiber C.top) Q (I ⊕ I) (n+n) where
  view := view C
  top := top C.top
  roots := doubled C.top C.roots
  generated := by rw [doubled_eq _ C.generated.le,C.generated,top_ker]
  invisible := doubled C.top C.invisible
  clip := clip C
  rows := C.rows.map Sum.inl ++ C.rows.map Sum.inr
  complete := by
    rintro (i|i)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩)

theorem roots_length : (chart C).roots.length = C.roots.length + C.roots.length := by
  simp [chart,doubled,lift,productGenerators]

theorem invisible_length :
    (chart C).invisible.length = C.invisible.length + C.invisible.length := by
  simp [chart,doubled,lift,productGenerators]

theorem rows_length : (chart C).rows.length = C.rows.length + C.rows.length := by
  simp [chart]

end GI.Abelian.Preliminary.Double
