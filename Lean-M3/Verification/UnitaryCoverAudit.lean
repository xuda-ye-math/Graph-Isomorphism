import GITheory.Group.Height.Outer.PSU.Cover.Family
import GITheory.Group.Height.Outer.PSU.Cover.Diagonal
import GITheory.Group.Height.Outer.PSU.Cover.Inversion

/-!
# Independent checks of the unitary comparison and chart

The matrix test spells out both forms and the action on columns.
The projective test begins with the standard matrix quotient in
dimension at least three. The remaining tests work over arbitrary
fields with nonidentity involution and in any central image.
-/

namespace GI.Verification.UnitaryCoverAudit

open Matrix GI.Height.OuterBudget.Unitary

universe v

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    {s δ : F}

theorem columns [Finite F] (hs : star s ≠ s) (n : ℕ) :
    ∃ (E : V (Fin (n+1)) F ≃ₗ[F] (Fin (n+3) → F))
      (M : SU (Fin (n+1)) F ≃* specialUnitaryGroup (Fin (n+3)) F),
      (∀ v w, ∑ i, star (E v i) * E w i =
        star v.1 * w.2.2 + star v.2.2 * w.1 + ∑ j, star (v.2.1 j) * w.2.1 j) ∧
      ∀ g v, (M g).val *ᵥ E v = E (g.val v) := by
  let w : Fin (n+3) ≃ Unit ⊕ Unit ⊕ Fin (n+1) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨E,hE⟩ := exists_coordinates hs w
  exact ⟨E,chartEquiv E hE,hE,chartEquiv_apply E hE⟩

theorem projective [Finite F] {n : ℕ} (hn : 3 ≤ n) (hs : star s ≠ s)
    (e : (specialUnitaryGroup (Fin n) F ⧸
      Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T) :
    ∃ q : SU (Fin (n-2)) F →* T, (∀ t, ∃ g, q g = t) ∧
      ∀ g, q g = 1 ↔ ∀ h, h * g = g * h := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  rw [show m+3-2 = m+1 by omega]
  obtain ⟨q,hq,hk⟩ := cover_exact hs e
  refine ⟨q,hq,fun g => ?_⟩
  change g ∈ q.ker ↔ _
  rw [hk,Subgroup.mem_center_iff]

theorem family [Nontrivial T] (h : Simple.ProjectiveUnitary.{_,v} T) :
    (∃ (m : ℕ) (K : Type v) (_ : Field K) (_ : Finite K),
      Nonempty ((SpecialLinearGroup (Fin (m+2)) K ⧸
        Subgroup.center (SpecialLinearGroup (Fin (m+2)) K)) ≃* T)) ∨
    ∃ (m : ℕ) (K : Type v) (_ : Field K) (_ : StarRing K) (_ : Finite K)
      (q : SU (Fin (m+1)) K →* T), (∃ b : K, star b ≠ b) ∧ (∀ t, ∃ g, q g = t) ∧
        ∀ g, q g = 1 ↔ ∀ k, k*g = g*k := by
  rcases h.linear_or_cover with hl|⟨m,K,_,_,_,q,hz,hq,hk⟩
  · exact Or.inl hl
  refine Or.inr ⟨m,K,inferInstance,inferInstance,inferInstance,q,hz,hq,fun g => ?_⟩
  change g ∈ q.ker ↔ _
  rw [hk,Subgroup.mem_center_iff]

theorem extend (hs : star s ≠ s) (f : (ι → F) →ₗ[F] (ι → F))
    (hf : ∀ x y, ∑ i, star (f x i) * f y i = ∑ i, star (x i) * y i) :
    ∃ (g : V ι F ≃ₗ[F] V ι F) (a b : F), a ≠ 0 ∧ b ≠ 0 ∧ LinearEquiv.det g = 1 ∧
      (∀ v w, form (g v) (g w) = form v w) ∧
      ∀ t x r, g (t,x,r) = (a*t,f x,b*r) := by
  obtain ⟨g,a,b,ha,hb,hg⟩ := exists_compensated hs f hf
  exact ⟨g.val,a,b,ha,hb,determinant g,preserve g,hg⟩

variable (q : SU ι F →* T)

theorem rays (hs : star s ≠ s) (hk : ∀ k, q k = 1 → ∀ b, b*k = k*b) (g h : SU ι F) :
    (∀ t : T, (∃ z u, q g * q (shift 0 z u) * (q g)⁻¹ = t) ↔
      (∃ z u, q h * q (shift 0 z u) * (q h)⁻¹ = t)) ↔
    ∃ c : F, c ≠ 0 ∧ g.val (0,0,1) = c • h.val (0,0,1) := by
  have hc : q.ker ≤ Subgroup.center (SU ι F) :=
    fun k he => Subgroup.mem_center_iff.mpr (hk k he)
  have hm (a : SU ι F) (t : T) :
      t ∈ (root q).map (MulAut.conj (q a)).toMonoidHom ↔
        ∃ z u, q a * q (shift 0 z u) * (q a)⁻¹ = t := by
    constructor
    · rintro ⟨_,⟨z,u,rfl⟩,he⟩
      exact ⟨z,u,he⟩
    rintro ⟨z,u,rfl⟩
    exact ⟨_,⟨z,u,rfl⟩,rfl⟩
  rw [← conj_root_eq_iff q hc hs g h]
  simp only [SetLike.ext_iff,hm]

theorem inversion (hs : star s ≠ s) (hk : ∀ k, q k = 1 → ∀ b, b*k = k*b)
    (hd : δ ≠ 0) (hδ : star δ = -δ) (a : MulAut T)
    (ha : ∀ t, (∃ z u, a (q (shift 0 z u)) = t) ↔ ∃ z u, q (shift 0 z u) = t)
    (hw : a (q (weyl ι δ hd hδ)) = q (weyl ι δ hd hδ))
    {x x' : ι → F} {z z' : F}
    (h : z + star z = -∑ i, star (x i) * x i)
    (h' : z' + star z' = -∑ i, star (x' i) * x' i)
    (he : a (q (shift x z h)) = q (shift x' z' h')) (hn : z ≠ 0) :
    z' ≠ 0 ∧ ∃ k : Admissible ((δ/z) • x) (-(δ^2)/z),
      ∀ y u (k' : Admissible y u),
        a (q (shift ((δ/z) • x) (-(δ^2)/z) k)) = q (shift y u k') →
          y = (δ/z') • x' ∧ u = -(δ^2)/z' := by
  have hc : q.ker ≤ Subgroup.center (SU ι F) :=
    fun k h₀ => Subgroup.mem_center_iff.mpr (hk k h₀)
  have hr : (root q).map a.toMonoidHom = root q := by
    ext t
    rw [mem_root,← ha]
    constructor
    · rintro ⟨_,⟨z,u,rfl⟩,hx⟩
      exact ⟨z,u,hx⟩
    rintro ⟨z,u,rfl⟩
    exact ⟨_,⟨z,u,rfl⟩,rfl⟩
  obtain ⟨hn',hi⟩ := weyl_chart_coordinates q hc hs hd hδ a hr hw he hn
  exact ⟨hn',admissible_invert hd hδ h hn,fun _ _ _ hu => hi rfl hu⟩

#print axioms exists_coordinates
#print axioms SU_eq_special
#print axioms chartEquiv_apply
#print axioms exists_chartEquiv
#print axioms cover_exact
#print axioms GI.Height.OuterBudget.Unitary.cover
#print axioms GI.Simple.ProjectiveUnitary.linear_or_cover
#print axioms GI.Simple.ProjectiveUnitary.of_cover
#print axioms det_norm_one
#print axioms exists_compensated
#print axioms GI.Height.OuterBudget.Unitary.exists_swap
#print axioms exists_scale
#print axioms conj_root_eq_iff
#print axioms admissible_invert
#print axioms inverse_roots_iff
#print axioms weyl_chart_coordinates
#print axioms weyl_chart
#print axioms columns
#print axioms projective
#print axioms family
#print axioms extend
#print axioms rays
#print axioms inversion

end GI.Verification.UnitaryCoverAudit
