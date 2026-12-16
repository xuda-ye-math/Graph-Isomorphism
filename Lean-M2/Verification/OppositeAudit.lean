import GITheory.Group.Height.Outer.Opposite.Permutation
import GITheory.Group.Height.Outer.Opposite.Quotient
import GITheory.Group.Height.Outer.Opposite.RankOne
import GITheory.Group.Height.Outer.Opposite.Sylow

/-!
# Outer estimates from an ordered pair

Expand the common kernel, the solvable and permutation bounds, and
the alternative using a cyclic complement of a Sylow subgroup.
-/

namespace GI.Verification.OppositeAudit

open GI.Simple GI.Height GI.Height.OuterBudget.Opposite Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G)
    (gen : P.toSubgroup ⊔ Q.toSubgroup = ⊤)
    (dis : Disjoint P.toSubgroup Q.toSubgroup)
    (orbit : ∀ R : Sylow p G, Disjoint P.toSubgroup R.toSubgroup →
      ∃ u ∈ P.toSubgroup, R.toSubgroup = Q.toSubgroup.map (MulAut.conj u).toMonoidHom)

include gen dis orbit in
theorem restriction_quotient :
    let U := P.toSubgroup
    let V := Q.toSubgroup
    ∃ f : (coordinates U V).range →* Outer G, Function.Surjective f ∧
      (∀ a : pair U V, f ((coordinates U V).rangeRestrict a) =
        QuotientGroup.mk' (inner G) a.val) ∧
      ∀ z, f z = 1 ↔ ∃ t : G, t ∈ normalizer U ∧ t ∈ normalizer V ∧
        (∀ x : U, (z.val.1.val x).val = t * x.val * t⁻¹) ∧
        (∀ y : V, (z.val.2.val y).val = t * y.val * t⁻¹) := by
  intro U V
  obtain ⟨f,hf,he,hk⟩ := coordinate_quotient gen (normalize_disjoint P Q dis orbit)
  refine ⟨f,hf,he,fun z => ?_⟩
  rw [hk]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t.val,t.property.1,t.property.2,?_,?_⟩
    · intro x
      rw [← ht]
      rfl
    · intro y
      rw [← ht]
      rfl
  · rintro ⟨t,hu,hv,hl,hr⟩
    exact ⟨⟨t,hu,hv⟩,Prod.ext
      (Subtype.ext (MulEquiv.ext fun x => Subtype.ext (hl x).symm))
      (Subtype.ext (MulEquiv.ext fun y => Subtype.ext (hr y).symm))⟩

include gen dis orbit in
theorem one_normalizer (d : ℕ)
    (h : Subgroup.derivedSeries (normalizer ((localAction P.toSubgroup Q.toSubgroup).range :
      Set (MulAut P.toSubgroup))) d = ⊥) :
    Subgroup.derivedSeries (Outer G) d = ⊥ ∧
      (∀ X : Subgroup (Outer G), height X ≤ d) ∧
      ∃ n, n^2 ≤ 256 * max (2^64) (volume G) ∧ ∀ X : Subgroup (Outer G), height X ≤ n := by
  have hd := derived_of_swap gen (normalize_disjoint P Q dis orbit)
    (swap_of_orbit P Q dis orbit) h
  obtain ⟨n,hn,hf⟩ := OuterBudget.Low.of_solvable
    ((Group.isSolvable_def (Outer G)).mpr ⟨d,hd⟩)
  exact ⟨hd,fun X => height.le_iff.mpr (At.derived_subgroup hd X),
    n,hn,fun X => height.le_iff.mpr (hf X)⟩

include gen dis orbit in
theorem two_heights (i j : ℕ)
    (left : ∀ X : Subgroup (localNormalizer P.toSubgroup Q.toSubgroup), height X ≤ i)
    (right : ∀ Y : Subgroup (localNormalizer Q.toSubgroup P.toSubgroup), height Y ≤ j)
    (X : Subgroup (Outer G)) : height X ≤ max i j :=
  height.le_iff.mpr (fits_of_local gen (normalize_disjoint P Q dis orbit)
    (fun A => height.le_iff.mp (left A)) (fun B => height.le_iff.mp (right B)) X)

theorem permuted {A I : Type} [Group A] [Finite A] [Finite I]
    (q : A →* Outer G) (hq : Function.Surjective q) (π : A →* Equiv.Perm I)
    (hk : Subgroup.derivedSeries π.ker 2 = ⊥) (hc : Nat.card I ≤ 240) :
    ∃ n, n^2 ≤ 256 * max (2^64) (volume G) ∧ ∀ X : Subgroup (Outer G), height X ≤ n := by
  obtain ⟨n,hn,hf⟩ := low_of_permutation_surjective A q hq π hk hc
  exact ⟨n,hn,fun X => height.le_iff.mpr (hf X)⟩

theorem torus {U H : Subgroup G} [IsCyclic H] (w : G) (d : ℕ)
    (hu : IsPGroup p U) (hp : ¬ p ∣ Nat.card H)
    (hn : normalizer (U : Set G) = U ⊔ H) (hd : 1 ≤ d)
    (hfix : ∀ a : pair U H, a ∈ Subgroup.derivedSeries (pair U H) d → ∀ x ∈ U, a.val x = x)
    (hw : ∀ h ∈ H, w*h*w⁻¹ = h⁻¹) (hc : centralizer (H : Set G) ≤ H)
    (hg : ∀ a : MulAut G, (∀ x ∈ U, a x = x) → (∀ x ∈ H, a x = x) → a w = w → a = 1) :
    (∃ S : Sylow p G, S.toSubgroup = U) ∧ Subgroup.derivedSeries (Outer G) (d+1) = ⊥ :=
  ⟨sylow_of_complement hu hp hn,weyl_outer hu hp hn hd hfix hw hc hg⟩

#print axioms normalize_orbit
#print axioms normalize_disjoint
#print axioms project_onto
#print axioms rank_one
#print axioms rank_one_ext
#print axioms commutator_common
#print axioms hall_conjugate
#print axioms normalize_complement
#print axioms sylow_of_complement
#print axioms weyl_outer
#print axioms intertwines
#print axioms coordinates_injective
#print axioms outer_section
#print axioms simultaneous
#print axioms coordinate_quotient
#print axioms outer_order
#print axioms outer_derived
#print axioms low_of_opposites
#print axioms fits_of_local
#print axioms swap_of_orbit
#print axioms derived_of_swap
#print axioms low_of_permutation
#print axioms low_of_permutation_surjective
#print axioms restriction_quotient
#print axioms one_normalizer
#print axioms two_heights
#print axioms permuted
#print axioms torus

end GI.Verification.OppositeAudit
