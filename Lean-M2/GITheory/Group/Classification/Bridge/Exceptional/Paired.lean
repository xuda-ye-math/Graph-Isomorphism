import GITheory.Group.Classification.Bridge.Exceptional.Perfect

/-!
# Pairing two commuting rank-one images

The two maps occur in both orders in the defining relation. Their product
is fixed because the images commute. If the product were trivial, the two
images would agree and hence be abelian. A nontrivial perfect image rules
this out.
-/

namespace GI.Simple.ExceptionalBridge

open scoped MatrixGroups

theorem pairedRoot {K M : Type*} [Field K] [Finite K] [Group M] {A : Subgroup M}
    {R : Subgroup (M × M)} (hK : 4 ≤ Nat.card K) (f g : SL(2,K) →* M)
    (hf : f ≠ 1) (hc : ∀ u v, Commute (f u) (g v))
    (ha : ∀ u, f u ∈ A) (hb : ∀ u, g u ∈ A)
    (hr : ∀ u, (f u, g u) ∈ R) (hs : ∀ u, (g u, f u) ∈ R) :
    ∃ ρ : SL(2,K) →* M, (∀ x, ρ x ∈ A ⊓ R.comap ((MonoidHom.id M).prod (MonoidHom.id M))) ∧
      ρ ≠ 1 := by
  let : Group.IsPerfect SL(2,K) := LinearRoot.perfect (Or.inr hK)
  let ρ : SL(2,K) →* M :=
    { toFun := fun x => f x * g x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul]
        exact (hc y x).mul_mul_mul_comm _ _ }
  refine ⟨ρ, fun x => ⟨A.mul_mem (ha x) (hb x), ?_⟩, ?_⟩
  · have hm : (f x * g x, g x * f x) ∈ R := R.mul_mem (hr x) (hs x)
    rw [← (hc x x).eq] at hm
    exact hm
  · intro h
    apply hf
    rw [← MonoidHom.range_eq_bot_iff, ← range_perfect f,
      Subgroup.commutator_eq_bot_iff_le_centralizer]
    rintro _ ⟨x, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨y, rfl⟩
    have hx : f x * g x = 1 := DFunLike.congr_fun h x
    rw [mul_eq_one_iff_eq_inv.mp hx]
    exact (hc y x).inv_right.eq

end GI.Simple.ExceptionalBridge
