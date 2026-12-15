import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Formal

/-!
# Reading an arbitrary element of the local wreath product

There are no additional letter positions. Decoding therefore recovers
the whole permutation and the local value at each input, even for a
wreath element outside the image of the label stabilizer.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit.Full

open Equiv Module GI.FiniteAlgebra GI.Vector.Source.Atoms GI.Position.Batches.Mixed
open scoped TensorProduct

variable {S H G : Type} [Group H] [Group G] [Fintype S] [DecidableEq S]
    {π : H →* Perm S} (O : SlotOrbit π) (B : O.Rep → Subgroup G)

def rowPerm : (layout O B).ambient →* Perm S where
  toFun w := ((rows S).trans w.val.outer).trans (rows S).symm
  map_one' := Perm.ext (fun _ => rfl)
  map_mul' g h := by
    apply Perm.ext
    intro x
    change (rows S).symm (g.val.outer (h.val.outer (rows S x))) =
      (rows S).symm (g.val.outer (rows S ((rows S).symm (h.val.outer (rows S x)))))
    rw [Equiv.apply_symm_apply]

variable (w : (layout O B).ambient) (x : S)

theorem row_outer :
    w.val.outer (.inl x) = .inl (rowPerm O B w x) :=
  ((rows S).apply_symm_apply (w.val.outer (.inl x))).symm

theorem row_kind : O.kind (rowPerm O B w x) = O.kind x := by
  have h := (layout O B).color_eq w (.inl x)
  rw [row_outer O B w x] at h
  exact Sum.inl.inj h

def value : B (O.kind x) :=
  ⟨w.val.base (.inl (rowPerm O B w x)),by
    have h : w.val.base (.inl (rowPerm O B w x)) ∈ B (O.kind (rowPerm O B w x)) :=
      (layout O B).local_mem w (.inl (rowPerm O B w x))
    rwa [row_kind] at h⟩

def decode : (O.table empty B).Shift (layout O B).ambient where
  π := rowPerm O B
  preserves := row_kind O B
  step w x := (value O B w x).val
  mem w x := (value O B w x).property
  mul g h x := by
    change (g*h).val.base (.inl (rowPerm O B (g*h) x)) =
      g.val.base (.inl (rowPerm O B g (rowPerm O B h x))) *
        h.val.base (.inl (rowPerm O B h x))
    rw [map_mul,Perm.mul_apply,← row_outer,Subgroup.coe_mul,Wreath.mul_base,
      Perm.inv_def,Equiv.symm_apply_apply]

theorem decoded : (decode O B).actual (fun _ => 1) w = w := by
  apply Subtype.ext
  refine Wreath.ext (funext ?_) (Perm.ext ?_)
  · rintro (x | ⟨⟨j,_⟩,_⟩)
    · change w.val.base (.inl (rowPerm O B w ((rowPerm O B w)⁻¹ x))) = _
      rw [Perm.inv_def,Equiv.apply_symm_apply]
    exact Empty.elim j
  rintro (x | ⟨⟨j,_⟩,_⟩)
  · exact (row_outer O B w x).symm
  exact Empty.elim j

end GI.Vector.Coordinates.SlotOrbit.Full

