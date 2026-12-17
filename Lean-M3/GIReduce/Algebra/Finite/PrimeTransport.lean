import GIReduce.Algebra.Finite.ScalarRestriction

/-!
# Modular p-group transport over extension fields

With field degree `e` and vector dimension `n`, the restricted vector space
has dimension `e*n`. The comparison count is therefore `(e*n+1)^2`, or
`(e*n+2)^2` in the affine case. Every orbit cap stays at `p^4` independently
of the field degree.
-/

namespace GI.FiniteAlgebra.Transport

open Module

variable {K G V X : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
  [DecidableEq V] [DecidableEq G] [Fintype X] [DecidableEq X]
  (ρ : LinearRight K G V) (b : Coordinates (ZMod p) K) (a : Coordinates K V)
  (σ : RightAction G X) (xs : List X) (s : List G) (e n : ℕ)

def primeTransport (rs ts : List V) : Option (GeneratorCoset G) :=
  pTransport (restrict (ZMod p) ρ) (expanded b a) σ xs s p (e*n)
    (expandRows b.gens rs) (expandRows b.gens ts)

def primeAffine (f : G → V) (hf : ρ.Cocycle f) (v w : V) : Option (GeneratorCoset G) :=
  pAffine (restrict (ZMod p) ρ) (expanded b a) σ xs s p (e*n) f hf v w

omit [Fact p.Prime] in
theorem prime_capacity : InvariantFlag.capacity p 1 = p^4 := rfl

variable [FiniteDimensional (ZMod p) K] [FiniteDimensional K V]
  (hσ : Function.Injective σ.toPerm) (hx : ∀ x, x ∈ xs) (hs : listGroup s = ⊤)
  (he : finrank (ZMod p) K = e) (hn : finrank K V = n) (hg : IsPGroup p G)

include hσ hx hs he hn hg

theorem primeTransport_correct (rs ts : List V) :
    answers (primeTransport ρ b a σ xs s e n rs ts) =
      {g | ρ.subspaces.act (rowSpan K rs) g = rowSpan K ts} := by
  have := FiniteDimensional.trans (ZMod p) K V
  have hd : finrank (ZMod p) V = e*n := by rw [← finrank_mul_finrank (ZMod p) K V, he, hn]
  rw [primeTransport, pTransport_correct _ _ _ _ _ _ _ hσ hx hs (Nat.card_zmod p).symm hd
    hg (Nat.card_zmod p).symm.dvd]
  exact Set.ext (fun g => expandRows_iff b ρ rs ts g)

theorem primeAffine_correct (f : G → V) (hf : ρ.Cocycle f) (v w : V) :
    answers (primeAffine ρ b a σ xs s e n f hf v w) = {g | (ρ.affine f hf).act v g = w} := by
  have := FiniteDimensional.trans (ZMod p) K V
  have hd : finrank (ZMod p) V = e*n := by rw [← finrank_mul_finrank (ZMod p) K V, he, hn]
  exact pAffine_correct (restrict (ZMod p) ρ) (expanded b a) σ xs s p (e*n)
    hσ hx hs (Nat.card_zmod p).symm hd hg (Nat.card_zmod p).symm.dvd f hf v w

end GI.FiniteAlgebra.Transport
