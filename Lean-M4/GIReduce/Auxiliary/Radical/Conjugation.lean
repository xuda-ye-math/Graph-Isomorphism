import GITheory.Auxiliary.Radical.Specification
import GIReduce.Auxiliary.Radical.System

/-!
# One computed conjugation rule for every label in a radical layer

Use linear systems for the section and the origin, and the diagonal
algorithm for each source lift. The target and the source evaluations
are independent of the label. The action can be evaluated on generators.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue
open GI.Position.Batches GI.Auxiliary.Common

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G H : Type*} [Group G] [Group H] {L : Layer F M}

namespace System

variable (S : L.System G H)

variable [Finite M] [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)
    (x : Basis (Fin m) F S.left.coeff) (y : Basis (Fin l) F S.right.coeff)
    (t : L.Target) (h : ∀ a, S.left.congruent S.right L.before t.u a)

def matchedBasis : IndexedBasis F L.matched :=
  L.pairs d b (S.first ▸ x) (S.second ▸ y)

def sectionAt : L.Section := L.lookup d b (S.matchedBasis d b x y).2

def origin := L.shift d b (S.matchedBasis d b x y).2

variable [IsSemisimpleRing L.base]

theorem origin_correct : L.linear (S.origin d b x y) = L.delta :=
  L.correct _ _ _

def conjugation :=
  (S.start d b x y t h).initial.rule (S.sectionAt d b x y)
    (S.origin_correct d b x y) (t.moved (S.origin d b x y))

theorem conjugation_exact :
    (S.conjugation d b x y t h).Unital ∧
      ∀ a, (S.conjugation d b x y t h).spatial a ↔ S.left.congruent S.right L.after t.u a :=
  S.initial t (S.choose d b x y t h) (S.sectionAt d b x y) (S.origin_correct d b x y)

end System

end Layer

end GI.Auxiliary.Radical
