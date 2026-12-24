import GITheory.Group.Simple.Factors
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Central quotients of fixed groups

The same derived group can sit inside an ambient matrix group or inside the
fixed subgroup itself. Passing between the two descriptions before taking
centers keeps the kernel equal to the center of the derived group, including
when the fixed group is imperfect.
-/

noncomputable section

namespace GI.Simple.ExceptionalBridge

variable {G L T : Type*} [Group G] [Group L] [Group T]

/-- A central kernel is the full center if its quotient is nonabelian simple. -/
theorem kernel_eq_center [IsSimpleGroup T] [Group.IsPerfect T] {N : Subgroup G}
    [N.Normal] (hn : N ≤ Subgroup.center G) (e : T ≃* G ⧸ N) :
    N = Subgroup.center G := by
  refine le_antisymm hn ?_
  let p := e.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  have hp : Function.Surjective p := e.symm.surjective.comp (QuotientGroup.mk'_surjective N)
  have hk : p.ker = N :=
    (MonoidHom.ker_comp_of_injective _ _ e.symm.injective).trans (QuotientGroup.ker_mk' N)
  intro x hx
  have h : p x ∈ Subgroup.center T := Subgroup.map_center_le_center hp ⟨x, hx, rfl⟩
  rw [center_bot, Subgroup.mem_bot] at h
  exact hk ▸ (show x ∈ p.ker from h)

/-- Transport an arbitrary central quotient in the projective case. -/
def projectiveCongr [IsSimpleGroup T] [Group.IsPerfect T] {N : Subgroup G}
    [N.Normal] (hn : N ≤ Subgroup.center G) (e : T ≃* G ⧸ N) (φ : G ≃* L) :
    T ≃* L ⧸ Subgroup.center L :=
  e.trans (QuotientGroup.congr _ _ φ (by rw [kernel_eq_center hn e, Subgroup.map_center_eq]))

/-- A quotient by the full center needs no simplicity assumption. -/
def centerCongr (φ : G ≃* L) : (G ⧸ Subgroup.center G) ≃* (L ⧸ Subgroup.center L) :=
  QuotientGroup.congr _ _ φ (Subgroup.map_center_eq φ)

/-- The projection required by the local models, with its exact kernel. -/
theorem central_image (e : T ≃* G ⧸ Subgroup.center G) :
    ∃ p : G →* T, Function.Surjective p ∧ p.ker = Subgroup.center G :=
  ⟨e.symm.toMonoidHom.comp (QuotientGroup.mk' _),
    e.symm.surjective.comp (QuotientGroup.mk'_surjective _),
    (MonoidHom.ker_comp_of_injective _ _ e.symm.injective).trans (QuotientGroup.ker_mk' _)⟩

/-- Forget the extra subtype layer on the derived subgroup. -/
def ambientDerived (H : Subgroup G) : commutator H ≃* ↥⁅H, H⁆ :=
  ((commutator H).equivMapOfInjective H.subtype H.subtype_injective).trans
    (MulEquiv.subgroupCongr H.map_subtype_commutator)

/-- An isomorphism identifies the intrinsic derived subgroups. -/
def derivedCongr (φ : G ≃* L) : commutator G ≃* commutator L :=
  (φ.subgroupMap _).trans
    (MulEquiv.subgroupCongr (map_commutator_of_surjective (f := φ.toMonoidHom) φ.surjective))

/-- The external quotient uses the commutator inside the ambient group. -/
def derivedCenterCongr {H : Subgroup G} {K : Subgroup L} (φ : H ≃* K) :
    (↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆) ≃* (↥⁅K, K⁆ ⧸ Subgroup.center ↥⁅K, K⁆) :=
  centerCongr ((ambientDerived H).symm.trans ((derivedCongr φ).trans (ambientDerived K)))

/-- Restrict an isomorphism using a membership test in both directions. -/
def restrict {H : Subgroup G} {K : Subgroup L} (φ : G ≃* L)
    (h : ∀ x : G, x ∈ H ↔ φ x ∈ K) : H ≃* K :=
  (φ.subgroupMap H).trans (MulEquiv.subgroupCongr (by
    ext y
    change y ∈ H.map φ.toMonoidHom ↔ y ∈ K
    rw [Subgroup.mem_map_equiv, h, φ.apply_symm_apply]))

/-- Intertwining suffices even when the endomorphisms are not invertible. -/
def fixedEquiv (α : G →* G) (β : L →* L) (φ : G ≃* L)
    (h : ∀ x, φ (α x) = β (φ x)) :
    α.eqLocus (MonoidHom.id _) ≃* β.eqLocus (MonoidHom.id _) :=
  restrict φ fun x => by
    change α x = x ↔ β (φ x) = φ x
    rw [← h, φ.injective.eq_iff]

/-- A fixed subgroup can also be given by intersecting with an ambient equalizer.
The conjugation identity already puts the image of every element back in `A`. -/
def ambientFixedEquiv {A : Subgroup G} (α : G →* G) (β : L →* L) (φ : A ≃* L)
    (h : ∀ x : A, α x.val = (φ.symm (β (φ x))).val) :
    ↥(A ⊓ α.eqLocus (MonoidHom.id _)) ≃* β.eqLocus (MonoidHom.id _) :=
  (Subgroup.subgroupOfEquivOfLe (show A ⊓ α.eqLocus (MonoidHom.id _) ≤ A from
    inf_le_left)).symm.trans (restrict φ fun x => by
      change (x.val ∈ A ∧ α x.val = x.val) ↔ β (φ x) = φ x
      rw [and_iff_right x.property, h, Subtype.val_inj, φ.symm_apply_eq])

/-- A graph presentation of a twist gives the same fixed group by intersection
with the diagonal. Only membership on the subgroup is needed. -/
def relationFixedEquiv {A : Subgroup G} (R : Subgroup (G × G)) (α : A →* A)
    (h : ∀ x y : A, (x.val, y.val) ∈ R ↔ α x = y) :
    ↥(A ⊓ R.comap ((MonoidHom.id _).prod (MonoidHom.id _))) ≃*
      α.eqLocus (MonoidHom.id _) :=
  (Subgroup.subgroupOfEquivOfLe
    (show A ⊓ R.comap ((MonoidHom.id _).prod (MonoidHom.id _)) ≤ A from
      inf_le_left)).symm.trans (MulEquiv.subgroupCongr (by
        ext x
        change (x.val ∈ A ∧ (x.val, x.val) ∈ R) ↔ α x = x
        rw [and_iff_right x.property, h]))

/-- Transport the projective derived group through a twist. -/
def fixedDerivedCenterCongr (α : G →* G) (β : L →* L) (φ : G ≃* L)
    (h : ∀ x, φ (α x) = β (φ x)) :
    let H := α.eqLocus (MonoidHom.id _)
    let K := β.eqLocus (MonoidHom.id _)
    (↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆) ≃* (↥⁅K, K⁆ ⧸ Subgroup.center ↥⁅K, K⁆) :=
  derivedCenterCongr (fixedEquiv α β φ h)

end GI.Simple.ExceptionalBridge

end
