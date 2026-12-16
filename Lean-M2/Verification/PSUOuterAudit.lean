import GITheory.Group.Height.Outer.PSU.Solvable

/-!
# Independent audit of the projective special unitary family

The middle-space orientation and the representation of the third derived
subgroup are checked before expanding the final matrix quotient. No
lower bound on the field size or the characteristic occurs.
-/

namespace GI.Verify.PSUOuter

open Matrix GI.Height.OuterBudget.Unitary

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

variable {F ι T : Type*} [Field F] [StarRing F] [Finite F] [Fintype ι] [Group T]
    [IsSimpleGroup T] [Group.IsPerfect T] {u δ : F}

theorem orientation (hu : star u ≠ u) (hd : δ ≠ 0) (hs : star δ = -δ)
    {A : (ι → F) →+ (ι → F)} {D : (ι → F) → F} (h : ChartLaw δ A D) :
    (∀ x, D x = 0) ∨ ∀ x, D x = ∑ i, star (x i) * x i :=
  h.orientation hd hs hu

theorem third [Nonempty ι] (q : SU ι F →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (hu : star u ≠ u)
    (hd : δ ≠ 0) (hs : star δ = -δ)
    (a : pair q δ hd hs) (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 3) :
    ∃ g : (ι → F) ≃ₗ[F] (ι → F), (∀ x y, B (g x) (g y) = B x y) ∧
      ∀ x z h, ∃ k, a.val (q (shift x z h)) = q (shift (g x) z k) :=
  (third_isometric q hk hu hd hs (fun b => translations_preserved q hq hk hu b.val
    ((mem_pair q δ hd hs _).mp b.property).1) a ha).1

theorem transported {n : ℕ} (hu : star u ≠ u) (e : (specialUnitaryGroup (Fin n) F ⧸
    Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 4 = ⊥ :=
  GI.Simple.ProjectiveUnitary.outer_derived
    ⟨n,F,inferInstance,inferInstance,inferInstance,⟨u,hu⟩,⟨e⟩⟩

theorem local_height {S : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    {n : ℕ} (hu : star u ≠ u) (e : (specialUnitaryGroup (Fin n) F ⧸
      Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* S)
    (D : Subgroup (MulAut S ⧸ (MulAut.conj (G := S)).range)) :
    GI.Height.height D ≤ 4 :=
  GI.Height.height.le_iff.mpr (GI.Height.At.derived_subgroup (transported hu e) D)

#print axioms orientation
#print axioms third
#print axioms transported
#print axioms local_height
#print axioms GI.Simple.ProjectiveUnitary.outer_solvable
#print axioms GI.Height.OuterBudget.Low.of_unitary
#print axioms GI.Height.OuterBudget.Estimates.of_non_unitary

end GI.Verify.PSUOuter
