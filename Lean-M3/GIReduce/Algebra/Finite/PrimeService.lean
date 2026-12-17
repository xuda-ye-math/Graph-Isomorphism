import GIReduce.Algebra.Finite.LinearService
import GIReduce.Algebra.Finite.PrimeTransport

/-!
# Modular replies to the genuine linear request

If the acting group is a p-group in characteristic p, prime-field
restriction and a computed complete invariant flag replace the general
orbit search. The local orbit cap is p^4.
-/

noncomputable section

namespace GI.FiniteAlgebra.Transport.LinearQuestion

open Module

variable {F H V P : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] [DecidableEq F] {p e : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) F] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]
  (q : LinearQuestion F H V P) (d : Basis (Fin e) (ZMod p) F)

def modular : Option (GeneratorCoset H) :=
  let := q.basis.equivFun.injective.decidableEq
  primeTransport q.action (Coordinates.fromBasis d) (Coordinates.fromBasis q.basis)
    q.faithful q.points q.generators e q.dimension q.source q.target

theorem modular_correct (h : IsPGroup p H) : answers (q.modular d) = q.solutions := by
  let := q.basis.equivFun.injective.decidableEq
  let : Module.Finite (ZMod p) F := Module.Finite.of_basis d
  let : Module.Finite F V := Module.Finite.of_basis q.basis
  exact primeTransport_correct q.action (Coordinates.fromBasis d) (Coordinates.fromBasis q.basis)
    q.faithful q.points q.generators e q.dimension q.injective q.complete q.generated
    (by rw [finrank_eq_card_basis d, Fintype.card_fin])
    (by rw [finrank_eq_card_basis q.basis, Fintype.card_fin]) h q.source q.target

def modularReply (h : IsPGroup p H) : q.Reply :=
  q.replyOfExact (q.modular d) (q.modular_correct d h)

end GI.FiniteAlgebra.Transport.LinearQuestion
