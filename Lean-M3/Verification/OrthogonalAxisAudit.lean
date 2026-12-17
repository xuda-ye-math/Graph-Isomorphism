import GITheory.Group.Height.Outer.Orthogonal.Axis.Faithful

/-!
# Independent checks of the orthogonal axis action

The matrix assertions expand the quadratic form and its polar pairing.
The group assertions expand the opposition relation and express the
pair stabilizer using an arbitrary lift of the opposite line.
-/

namespace GI.Verify.OrthogonalAxis

open GI.Orthogonal GI.Height.OuterBudget.Quad QuadraticMap

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}

/-- This covers the binary case without a unit different from one. -/
theorem large_shifts (hr : R.polarBilin.Nondegenerate) (hd : 5 ≤ Module.finrank F Z)
    (x : Z) : shear R x 1 ∈ ⁅group (form R),group (form R)⁆ :=
  shift_mem ⟨hr,by omega,Or.inr hd,by omega⟩ x

theorem opposite_pairs (hr : R.polarBilin.Nondegenerate)
    (hp : 1 ≤ Module.finrank F Z) (hs : 3 ≤ Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (ht : Module.finrank F Z = 2 → ∀ z, R z = 0 → z = 0)
    (e f : Model F Z) (he : e.1.1 * e.1.2 + R e.2 = 0)
    (hf : f.1.1 * f.1.2 + R f.2 = 0)
    (hne : e.1.1 * f.1.2 + e.1.2 * f.1.1 + polar R e.2 f.2 ≠ 0) :
    ∃ g : (⁅group (form R),group (form R)⁆ : Subgroup (Model F Z ≃ₗ[F] Model F Z)),
      ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
      e = c • g.val ((1,0),0) ∧ f = d • g.val ((0,1),0) :=
  pair_transitive (R := R) ⟨hr,hp,hs,ht⟩ e f he hf (by rwa [modelQ_polar])

variable (hr : Regular R) (q : Omega R →* T) (hk : q.ker ≤ Subgroup.center (Omega R))

include hk in
theorem separation (g h : Omega R) :
    ((translations hr q).map (MulAut.conj (q g)).toMonoidHom =
      (translations hr q).map (MulAut.conj (q h)).toMonoidHom ↔
      ∃ c : F, c ≠ 0 ∧ g.val ((1,0),0) = c • h.val ((1,0),0)) ∧
    ((∀ t ∈ (translations hr q).map (MulAut.conj (q g)).toMonoidHom,
      t ∈ Subgroup.normalizer ((translations hr q).map (MulAut.conj (q h)).toMonoidHom) →
        t = 1) ↔ polar (modelQ R) (g.val ((1,0),0)) (h.val ((1,0),0)) ≠ 0) :=
  ⟨conj_translations_eq_iff hr q hk g h,axisRoot_opp_iff hr q hk g h⟩

include hk in
theorem faithful [IsSimpleGroup T] (hq : Function.Surjective q)
    (w : Omega R) (hw : ∃ c : F, c ≠ 0 ∧ w.val ((1,0),0) = c • ((0,1),0))
    (a b : MulAut T)
    (ha : (translations hr q).map a.toMonoidHom = translations hr q)
    (hb : (translations hr q).map b.toMonoidHom = translations hr q)
    (ha' : ((translations hr q).map (MulAut.conj (q w)).toMonoidHom).map a.toMonoidHom =
      (translations hr q).map (MulAut.conj (q w)).toMonoidHom)
    (hb' : ((translations hr q).map (MulAut.conj (q w)).toMonoidHom).map b.toMonoidHom =
      (translations hr q).map (MulAut.conj (q w)).toMonoidHom)
    (he : ∀ x : Z, a (q (shift hr x)) = b (q (shift hr x))) : a = b := by
  obtain ⟨c,hc,hw⟩ := hw
  obtain ⟨d,hd,hf⟩ := flip_left hr
  have h : (translations hr q).map (MulAut.conj (q w)).toMonoidHom = other hr q := by
    apply (conj_translations_eq_iff hr q hk w (flip hr)).mpr
    refine ⟨c/d,div_ne_zero hc hd,?_⟩
    rw [hf,smul_smul,div_mul_cancel₀ _ hd]
    exact hw
  rw [h] at ha' hb'
  let A : pair hr q := ⟨a,(mem_pair hr q _).mpr ⟨ha,ha'⟩⟩
  let B : pair hr q := ⟨b,(mem_pair hr q _).mpr ⟨hb,hb'⟩⟩
  exact congrArg Subtype.val (pair_ext hr q hq hk (a := A) (b := B) he)

#print axioms large_shifts
#print axioms opposite_pairs
#print axioms separation
#print axioms faithful
#print axioms reflect_mem
#print axioms exists_anisotropic_perp
#print axioms block_shear
#print axioms anisotropic_shift_mem
#print axioms shift_mem
#print axioms chart_witness
#print axioms move_to_chart
#print axioms transitive
#print axioms pair_transitive
#print axioms shift_eigen_fixed
#print axioms translations_normalizer_iff
#print axioms conj_translations_eq_iff
#print axioms axisRoot_normalizer_iff
#print axioms exists_shift_fix
#print axioms translations_opp_iff
#print axioms axisRoot_opp_iff
#print axioms boundary_proportional
#print axioms fixed_conjugates
#print axioms axisRoot_fixed
#print axioms pair_ext

end GI.Verify.OrthogonalAxis
