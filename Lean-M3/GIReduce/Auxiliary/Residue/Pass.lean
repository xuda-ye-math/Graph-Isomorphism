import GIReduce.Auxiliary.Residue.Origin
import GIReduce.Auxiliary.Residue.Coordinates

/-!
# Testing a semisimple image and entering the next layer

Both coefficient algebras are obtained from input bases. On success
the test of the identity produces the new origin in the input algebra.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)

structure Passed where
  base : E.Origin B u π
  level : E.Level B base.target π
  exact : ∀ i, E.equation B base.target i ↔ E.equation B u i

inductive Pass (n s : ℕ) where
  | full (z : E.Passed B u π)
  | proper (z : Restriction (E.equation B u) s)
  | smaller (z : (E.map π).Obstacle (B.map π) (Units.map π.toMonoidHom u) n)

variable [Finite M] [Finite W] [Finite F] [IsSemisimpleRing W]
    (he : Spanning E.coeff) (hb : Spanning B.coeff) (hs : Function.Surjective π)
    {s : ℕ} (L : Access (G × H) s)

variable [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (w : Basis (Fin n) F W)
  (a : Basis (Fin m) F E.coeff) (b : Basis (Fin l) F B.coeff)

def pass : E.Pass B u π n s := by
  have : IsSemisimpleRing (E.map π).coeff := (he.image π hs).semisimple
  have : IsSemisimpleRing (B.map π).coeff := (hb.image π hs).semisimple
  match (E.map π).first (B.map π) (Units.map π.toMonoidHom u) L d w
      (Computed.image π w a).2 (Computed.image π w b).2 with
  | .proper z => exact .proper (z.weaken fun _ h => (E.image B π).mp (E.necessary B π h))
  | .smaller z => exact .smaller z
  | .full all =>
    have h := fun i => (E.image B π).mpr (all i)
    have ht := E.enter B u π d w a b h
    exact .full ⟨E.origin B u π d w a b (h 1),ht.1,ht.2⟩

end Family

end GI.Auxiliary.Residue
