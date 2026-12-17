import GITheory.Group.Height.Outer.Geck.Triangular.Final

/-!
# Existence and uniqueness of the three triangular components

The components are matrices. No uniqueness is asserted for their
expressions as linear combinations of bracket words.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] {A : Mat b K}

theorem triangular_unique :
    A ∈ adjoint b K ↔
      ∃! t : Mat b K × Mat b K × Mat b K,
        t.1 ∈ Submodule.span K (Set.range (H K)) ∧
        t.2.1 ∈ Submodule.span K {x | ∃ w i, nested (E K) w i = x} ∧
        t.2.2 ∈ Submodule.span K {x | ∃ w i, nested (F K) w i = x} ∧
        t.1 + t.2.1 + t.2.2 = A := by
  change A ∈ (adjoint b K).toSubmodule ↔ _
  rw [triangular]
  constructor
  · intro ha
    obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨d,hd,x,hx,rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨(d,x,y),⟨hd,hx,hy,rfl⟩,?_⟩
    rintro ⟨d',x',y'⟩ ⟨hd',hx',hy',he⟩
    change d' + x' + y' = d + x + y at he
    have hz : d' - d + (x' - x) + (y' - y) = 0 := by
      rw [sub_add_sub_comm,sub_add_sub_comm,he,sub_self]
    obtain ⟨hdx,hxx,hyx⟩ := triangular_zero (Submodule.sub_mem _ hd' hd)
      (Submodule.sub_mem _ hx' hx) (Submodule.sub_mem _ hy' hy) hz
    exact Prod.ext (sub_eq_zero.mp hdx) (Prod.ext (sub_eq_zero.mp hxx) (sub_eq_zero.mp hyx))
  · rintro ⟨⟨d,x,y⟩,⟨hd,hx,hy,rfl⟩,_⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hd,_,hx,rfl⟩,_,hy,rfl⟩

end GI.Geck.Bruhat
