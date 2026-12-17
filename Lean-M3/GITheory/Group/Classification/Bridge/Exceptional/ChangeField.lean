import GITheory.Group.Classification.Bridge.Exceptional.Transport
import GITheory.Group.Geck.Frobenius

/-!
# A change of field in the Geck representation

Changing coefficients identifies the two generated groups. The identification
respects the diagram and field operation for any isomorphism of the coefficient
fields, so no choice of an embedding of the base field enters the result.
-/

noncomputable section

namespace GI.Geck

open RootPairing

variable {E F : Type*} [Field E] [Field F]

/-- Conjugation along a semilinear basis identification. The source is the group
of units in the endomorphism ring and the target consists of linear equivalences. -/
def conjugateGL {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module E V] [Module F W]
    {φ : E →+* F} {ψ : F →+* E} [RingHomInvPair φ ψ] [RingHomInvPair ψ φ]
    (s : V ≃ₛₗ[φ] W) : LinearMap.GeneralLinearGroup E V ≃* (W ≃ₗ[F] W) :=
  (Units.mapEquiv s.conjRingEquiv.toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F W)

theorem conjugateGL_apply {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module E V] [Module F W] {φ : E →+* F} {ψ : F →+* E}
    [RingHomInvPair φ ψ] [RingHomInvPair ψ φ] (s : V ≃ₛₗ[φ] W)
    (g : LinearMap.GeneralLinearGroup E V) (x : V) :
    conjugateGL s g (s x) = s (g.val x) := by
  change s (g.val (s.symm (s x))) = _
  rw [s.symm_apply_apply]

namespace ChangeField

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (φ : E ≃+* F)

attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Apply the field isomorphism separately to every coordinate. -/
def coordinates (I : Type*) : (I → E) ≃ₛₗ[(↑φ : E →+* F)] (I → F) :=
  { toEquiv := (Equiv.refl I).arrowCongr φ.toEquiv
    map_add' := fun x y => funext fun j => map_add φ (x j) (y j)
    map_smul' := fun a x => funext fun j => map_mul φ a (x j) }

theorem coordinates_apply (x : Index b → E) (j : Index b) :
    coordinates φ (Index b) x j = φ (x j) := rfl

def ambient (b : P.Base) :
    ((Index b → E) ≃ₗ[E] (Index b → E)) ≃* ((Index b → F) ≃ₗ[F] (Index b → F)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv E _).symm.trans
    (conjugateGL (coordinates φ (Index b)))

theorem ambient_apply (g : (Index b → E) ≃ₗ[E] (Index b → E)) (x : Index b → E) :
    ambient φ b g (coordinates φ _ x) = coordinates φ _ (g x) :=
  conjugateGL_apply (coordinates φ (Index b))
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv E _).symm g) x

theorem map_flip (x : Index b → E) :
    coordinates φ _ (flip b E x) = flip b F (coordinates φ _ x) := by
  funext j
  cases j <;> rfl

variable [Fintype ι] [P.IsReduced]

theorem map_positive (i : b.support) (a : E) (x : Index b → E) :
    coordinates φ _ (positive i a x) = positive i (φ a) (coordinates φ _ x) := by
  change coordinates φ _ (step i a x) = step i (φ a) (coordinates φ _ x)
  funext j
  cases j <;>
    simp only [coordinates_apply, step, total, translate, apply_ite φ, map_add, map_mul,
      map_pow, map_natCast, map_intCast, map_sum]

theorem map_negative (i : b.support) (a : E) (x : Index b → E) :
    coordinates φ _ (negative i a x) = negative i (φ a) (coordinates φ _ x) := by
  simp only [negative, mul_apply_eq_comp, map_flip, map_positive]

theorem ambient_positive (i : b.support) (a : E) :
    ambient φ b (positive i a) = positive i (φ a) := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (coordinates φ _).surjective y
  rw [ambient_apply, map_positive]

theorem ambient_negative (i : b.support) (a : E) :
    ambient φ b (negative i a) = negative i (φ a) := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (coordinates φ _).surjective y
  rw [ambient_apply, map_negative]

theorem map_group (b : P.Base) : (group b E).map (ambient φ b).toMonoidHom = group b F := by
  rw [group, group, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, a, rfl | rfl⟩, rfl⟩
    · exact ⟨i, φ a, Or.inl (ambient_positive φ i a)⟩
    · exact ⟨i, φ a, Or.inr (ambient_negative φ i a)⟩
  · rintro ⟨i, y, hy⟩
    obtain ⟨a, rfl⟩ := φ.surjective y
    rcases hy with rfl | rfl
    · exact ⟨_, ⟨i, a, Or.inl rfl⟩, ambient_positive φ i a⟩
    · exact ⟨_, ⟨i, a, Or.inr rfl⟩, ambient_negative φ i a⟩

/-- Base change for the entire generated group. -/
def congr (b : P.Base) : group b E ≃* group b F :=
  ((ambient φ b).subgroupMap _).trans (MulEquiv.subgroupCongr (map_group φ b))

theorem congr_apply (g : group b E) (x : Index b → E) :
    (congr φ b g).val (coordinates φ _ x) = coordinates φ _ (g.val x) :=
  ambient_apply φ g.val x

variable (D : Diagram b) (τ : E ≃+* E) (σ : F ≃+* F)

omit [Fintype ι] [P.IsReduced] in
theorem map_action (h : ∀ x, φ (τ x) = σ (φ x)) (x : Index b → E) :
    coordinates φ _ (D.action τ x) = D.action σ (coordinates φ _ x) := by
  funext k
  cases k with
  | inl i =>
    obtain ⟨j, rfl⟩ := D.base.surjective i
    rw [coordinates_apply, D.action_left, D.action_left, coordinates_apply, h]
  | inr i =>
    obtain ⟨j, rfl⟩ := D.root.surjective i
    rw [coordinates_apply, D.action_right, D.action_right, coordinates_apply, h]

variable [Finite E] [Finite F]

/-- The change of field intertwines every compatible diagram-field twist. -/
theorem congr_twist (h : ∀ x, φ (τ x) = σ (φ x)) (g : group b E) :
    congr φ b (D.twist τ g) = D.twist σ (congr φ b g) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := (D.action σ).surjective y
  obtain ⟨x, rfl⟩ := (coordinates φ _).surjective z
  change (congr φ b (D.twistHom τ g)).val _ = (D.twistHom σ (congr φ b g)).val _
  rw [← D.twist_spec, congr_apply, ← map_action φ D τ σ h, congr_apply,
    ← D.twist_spec, map_action φ D τ σ h]

/-- Equal field orders give the standard extension, with the base-field power
preserved by any choice of isomorphism. -/
def standardField {p m e : ℕ} [Fact p.Prime] (hm : 0 < m) (he : 0 < e)
    (hc : Nat.card E = (p ^ m) ^ e) : E ≃+* GaloisField p (m * e) := by
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite (GaloisField p (m * e))
  exact FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc,
      GaloisField.card p _ (Nat.mul_pos hm he).ne', pow_mul])

/-- Passing to the standard extension preserves the fixed subgroup itself. -/
def standardFixed {p m e : ℕ} [Fact p.Prime] (hm : 0 < m) (he : 0 < e)
    (hc : Nat.card E = (p ^ m) ^ e) (hτ : ∀ x, τ x = x ^ (p ^ m)) :
    D.subgroup τ ≃* D.standard p m e := by
  let θ := standardField hm he hc
  let ρ := iterateFrobeniusEquiv (GaloisField p (m * e)) p m
  have h : ∀ x, θ (τ x) = ρ (θ x) := fun x => by
    rw [hτ, map_pow]
    exact (iterateFrobeniusEquiv_def _ p m (θ x)).symm
  exact Simple.ExceptionalBridge.fixedEquiv (D.twist τ).toMonoidHom (D.twist ρ).toMonoidHom
    (congr θ b) (congr_twist θ D τ ρ h)

end ChangeField

end GI.Geck

end
