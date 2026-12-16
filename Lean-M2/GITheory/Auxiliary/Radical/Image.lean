import GITheory.Auxiliary.Radical.Corner

/-!
# The image of the radical in the layer test

The radical image is a left ideal. When it is also a right ideal its
projection is a coefficient element. The two-sided case therefore
provides endpoints in the current coefficient algebra itself.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

open Commutant

variable (s : L.Section) {a : G} {g h : L.motions}


def generated (v : L.V) := Algebra.adjoin F (Set.range (K.evaluate s v))

theorem contains_base (v : L.V) : algebra K.coeff ≤ K.generated s v := by
  intro t ht
  exact Algebra.subset_adjoin ⟨(⟨t,ht⟩,0),add_zero _⟩

def imageSpace (v : L.V) := Residue.Radical.space (K.generated s v)

theorem preserves {v : L.V} (t : End F (W M)) (ht : t ∈ K.generated s v)
    {x : W M} (hx : x ∈ K.imageSpace s v) : t x ∈ K.imageSpace s v :=
  Residue.Radical.invariant (K.generated s v) ht hx

def imageIdeal (v : L.V) : Ideal (W M) where
  carrier := K.imageSpace s v
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' c _ hx := K.preserves s _ (K.contains_base s v (contains K.coeff c)) hx

theorem transport_image [Finite M] {w : L.V} (hw : L.linear w = L.delta) {y : L.V}
    (hg : K.valid a g) (hh : S.hits w a g y) :
    (K.imageSpace s (-w)).map (LinearMap.mulRight F (L.image g).val) = K.imageSpace s y :=
  (K.realize_hit s hw y hg hh).necessary

namespace Corner

variable {K} (D : K.Corner)

/-- The source ideal is exactly the range of right multiplication by f. -/
def cuts (v : L.V) := ∀ x, x ∈ K.imageSpace s v ↔ x*D.f.val = x

theorem into {v : L.V} (hc : D.cuts s v) (x : W M) : x*D.f.val ∈ K.imageSpace s v :=
  (hc _).mpr (by rw [mul_assoc,D.idem.eq])

theorem stable {v : L.V} (hc : D.cuts s v) (t : End F (W M))
    (ht : t ∈ K.generated s v) (x : W M) : t (x*D.f.val)*D.f.val = t (x*D.f.val) :=
  (hc _).mp (K.preserves s t ht (D.into s hc x))

theorem unchanged {v : L.V} (hc : D.cuts s v) (u : (W M)ˣ) :
    (K.imageSpace s v).map (LinearMap.mulRight F u.val) = K.imageSpace s v := by
  have key (a b : W M) (h : a ∈ K.imageSpace s v) : a*b ∈ K.imageSpace s v := by
    apply (hc _).mpr
    rw [mul_assoc,← D.central,← mul_assoc,(hc _).mp h]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact key _ _ hx
  · intro x hx
    refine ⟨x*(u⁻¹).val,key _ _ hx,?_⟩
    change x*(u⁻¹).val*u.val = x
    rw [mul_assoc,Units.inv_mul,mul_one]

end Corner

theorem has_corner [Finite M] [IsSemisimpleRing K.coeff] {v : L.V}
    (h : (K.imageIdeal s v).IsTwoSided) : ∃ D : K.Corner, D.cuts s v := by
  obtain ⟨f,hi,hc,he⟩ := Parts.central_ideal (K.imageIdeal s v)
  have hm : f ∈ K.coeff := by
    apply Commutant.invariant K.coeff hi hc
    intro t ht x
    exact (he _).mp (K.preserves s t (K.contains_base s v ht)
      ((he _).mpr (by rw [mul_assoc,hi.eq])))
  exact ⟨⟨⟨f,hm⟩,hi,hc⟩,he⟩

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
