import GITheory.Group.Classification.Bridge.Exceptional.ChangeField
import GITheory.Group.Classification.Explicit

/-!
# From exceptional-group isomorphisms to the local classification alternatives

The split model uses the whole group. The diagram and large Ree models admit
intermediate subgroups, and in each of them the derived group itself works.
These constructions never assume that the fixed group is perfect. In particular,
the large Ree construction includes the Tits parameter.
-/

namespace GI.Simple.ExceptionalBridge

universe u v w
variable {T : Type u} [Group T] {G : Type w} [Group G]

section Geck

variable {ι M N : Type v} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [P.IsReduced] {b : P.Base}
  {E : Type v} [Field E] [Finite E]

/-- The split model only asks for a central image of the generated group. -/
theorem split (hb : Geck.SplitType b) (φ : G ≃* Geck.group b E)
    (h : Nonempty (T ≃* G ⧸ Subgroup.center G)) : SplitExceptional.{u,v} T := by
  obtain ⟨i⟩ := h
  obtain ⟨p, hp, hk⟩ := central_image (i.trans (centerCongr φ))
  exact ⟨ι, M, N, inferInstance, inferInstance, inferInstance, P, inferInstance, b,
    hb, E, inferInstance, inferInstance, p, hp, hk.le⟩

variable (D : Geck.Diagram b) {p m e : ℕ} [Fact p.Prime]

/-- The source is a quotient of the commutator in the ambient group.
The target takes the commutator inside the standard fixed group. -/
theorem diagram_of_fixed (hm : 0 < m) (hb : Geck.TwistedType b e) {H : Subgroup G}
    (φ : H ≃* D.standard p m e)
    (h : Nonempty (T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)) :
    DiagramExceptional.{u,v} T := by
  obtain ⟨i⟩ := h
  let ψ := (ambientDerived H).symm.trans (derivedCongr φ)
  obtain ⟨q, hq, hk⟩ := central_image (i.trans (centerCongr ψ))
  exact ⟨ι, M, N, inferInstance, inferInstance, inferInstance, P, inferInstance, b,
    D, p, inferInstance, m, e, hm, hb,
    commutator (D.standard p m e), le_rfl, q, hq, hk.le⟩

/-- It is enough to intertwine the two twists over the source field.
Base change supplies the comparison with the standard extension. -/
theorem diagram (hm : 0 < m) (hb : Geck.TwistedType b e) (hc : Nat.card E = (p ^ m) ^ e)
    {A : Subgroup G} (α : G →* G) (τ : E ≃+* E) (hτ : ∀ x, τ x = x ^ (p ^ m))
    (φ : A ≃* Geck.group b E)
    (hφ : ∀ x : A, α x.val = (φ.symm (D.twist τ (φ x))).val)
    (h : let H := A ⊓ α.eqLocus (MonoidHom.id _)
         Nonempty (T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)) :
    DiagramExceptional.{u,v} T := by
  have he : 0 < e := by rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  let ψ := ambientFixedEquiv α (D.twist τ).toMonoidHom φ hφ
  exact diagram_of_fixed D hm hb
    (ψ.trans (Geck.ChangeField.standardFixed D τ hm he hc hτ)) h

end Geck

section Ree

variable {m : ℕ} {F : Type v} [Field F] [Finite F] {H : Subgroup G}

/-- The local small Ree model already describes the group after the quotient. -/
theorem smallReeModel [CharP F 3] (hc : Nat.card F = 3 ^ (2*m+1))
    (φ : (↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆) ≃*
      Ree.group (iterateFrobeniusEquiv F 3 m))
    (h : Nonempty (T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)) :
    SmallRee.{u,v} T := by
  obtain ⟨i⟩ := h
  exact ⟨m, F, inferInstance, inferInstance, inferInstance, hc, ⟨(i.trans φ).symm⟩⟩

/-- The local Wilson model allows a central quotient of the derived group.
No restriction on `m` is needed. -/
theorem largeReeModel [CharP F 2] (hc : Nat.card F = 2 ^ (2*m+1))
    (φ : H ≃* Wilson.group (iterateFrobeniusEquiv F 2 (m+1)))
    (h : Nonempty (T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)) :
    LargeRee.{u,v} T := by
  obtain ⟨i⟩ := h
  let W := Wilson.group (iterateFrobeniusEquiv F 2 (m+1))
  obtain ⟨q, hq, hk⟩ := central_image (i.trans (derivedCenterCongr φ))
  exact ⟨m, F, inferInstance, inferInstance, inferInstance, hc,
    ⁅W, W⁆, le_rfl, W.commutator_le_self, q, hq, hk.le⟩

end Ree

end GI.Simple.ExceptionalBridge
