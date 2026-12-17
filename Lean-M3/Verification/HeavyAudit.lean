import GIReduce.Abelian.Heavy.Lists
import GITheory.Abelian.Heavy.Normalizer.Alternative

/-!
# Independent checks of the invariant large-factor construction

Both statements expose the actual data given to the program. The
radical description is equivalent to the output test for all finite
groups. Only the quantitative consequence uses the linear action and
the explicit bound for outer automorphism orders.
-/

namespace GI.Verification.HeavyAudit

open GI.Abelian.Heavy GI.Height GI.Service Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X] [DecidableEq X]
    [DecidableEq G] (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) (t : List G)
    {π : G →* K} (onto : Surjective π) (kernel : listGroup t = π.ker)
include onto kernel

theorem radical_test (c : ChiefSeries K ⊤) (E : Subgroup K) [E.Normal] {m : ℕ}
    (hm : Nat.card K ≤ 2^m) :
    (∃ l, GI.Abelian.Heavy.Compute.lists D s hs t = some l ∧ listGroup l = E.comap π) ↔
    ∃ M : Subgroup (K ⧸ c.intersection), ∃ _ : M.Normal, MinimalNormal M ∧
      Position.Batches.terminal (M.comap (QuotientGroup.mk' c.intersection)) m = E ∧
      c.intersection ≤ centralizer (E : Set K) ∧ 2 * mass K < 3 * mass M := by
  have : Group.IsSolvable (QuotientGroup.mk' c.intersection).ker := by
    rw [QuotientGroup.ker_mk']; infer_instance
  rw [← GI.Abelian.Heavy.Compute.lists_correct D s hs t onto kernel,
    accept_iff_exists (QuotientGroup.mk'_surjective _) (radical_free c) hm E,
    QuotientGroup.ker_mk']
  rfl

theorem linear_outcome {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ} (outer : Simple.OuterOrder.{0} c)
    (faithful : Injective σ) (irr : Linear.Irreducible σ) (size : Nat.card V ≤ 2^w) :
    (GI.Abelian.Heavy.Compute.lists D s hs t = none ∧ mass K ≤ 3*((291+4*c)*w)) ∨
    ∃ l : List G, GI.Abelian.Heavy.Compute.lists D s hs t = some l ∧
      l.length ≤ Fintype.card X ^ 2 ∧ ∃ E : Subgroup K, ∃ _ : E.Characteristic,
      Group.IsPerfect E ∧ listGroup l = E.comap π ∧
      2 * (mass (K ⧸ E) + mass (center E)) < mass (E ⧸ center E) ∧
      mass (K ⧸ E) + Nat.clog 2 (Nat.card (center E)) ≤ (292+4*c)*w := by
  cases he : GI.Abelian.Heavy.Compute.lists D s hs t with
  | none =>
    exact Or.inl ⟨rfl,Normalizer.rejected outer faithful irr size
      ((GI.Abelian.Heavy.Compute.lists_none D s hs t onto kernel).mp he)⟩
  | some l =>
    obtain ⟨E,_,accept,hg,_⟩ :=
      GI.Abelian.Heavy.Compute.lists_some D s hs t onto kernel he
    exact Or.inr ⟨l,rfl,GI.Abelian.Heavy.Compute.length D s hs t he,E,
      inferInstance,accept.perfect,hg,accept.strict,
      Normalizer.accepted_bits outer faithful irr size accept⟩

#print axioms radical_test
#print axioms linear_outcome
#print axioms GI.Abelian.Heavy.Compute.lists
#print axioms GI.Abelian.Heavy.Compute.lists_alternative
#print axioms GI.Abelian.Heavy.Compute.total_eq
#print axioms GI.Abelian.Heavy.Accept.characteristic
#print axioms GI.Abelian.Heavy.Accept.unique
#print axioms GI.Abelian.Heavy.Accept.transport
#print axioms GI.Abelian.Heavy.Accept.power
#print axioms GI.Abelian.Heavy.Accept.transitive
#print axioms GI.Abelian.Heavy.Bounds.alternative
#print axioms GI.Abelian.Heavy.Normalizer.alternative

end GI.Verification.HeavyAudit
