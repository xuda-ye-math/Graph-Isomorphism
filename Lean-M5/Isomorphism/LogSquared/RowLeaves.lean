import Isomorphism.LogSquared.RowWhole
import Isomorphism.LogSquared.RowTable
import Isomorphism.LogSquared.RowPath

/-!
# The two external homogeneous leaf calls

Both use the same table program and second pass. The coprime call
requires only the original slot estimate and coprimality of the root
linear image. Only the dispatch and comparison ledger is priced here.
-/

set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable [Fintype (Whole C c main (orbits C))] (f : PolarFacts)

variable {a b u v w g l : ℕ} {params : Faithful.Parameters}
    (T : GI.Enumeration.Passes params d)
    (D : Direct (cutoff params.domains))
    (price : Pass.Priced T a b u v w g l) (ok : T.Correct)
variable (h5 : 5 ≤ d)

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) (hd : N.dimension ≤ n)

include ok price in
set_option maxHeartbeats 1200000 in
theorem ordinary_paid (x : N.VectorPair) :
    let L := entries C c main S π hπ hn hd scalarCoefficient tracePower traceCoefficient_pos
      (supplied C c main S π hπ hn) (suppliedRequests C c main f S π hπ hn hd)
    x.Good (value T D C c main h5 x L) ∧
    ledger T D C c main h5 x L ≤ LogSquaredBudget
      (rowA (GI.LogSquared.Whole.priceA params a w g D.fee) (1024*scalarCoefficient))
      (rowB (13 * GI.LogSquared.Whole.priceB params b u v g l)
        (Row.polynomialPower*scalarCoefficient + (132+widthPower)*2 + ScalarRates.overhead tracePower))
      (envelope N (N.action.weight+n)) d := by
  intro L
  exact paid T D price ok C c main h5 x L (i := 1024*scalarCoefficient)
    (n := N.action.weight+n) (l := Row.polynomialPower*scalarCoefficient +
      (132+widthPower)*2 + ScalarRates.overhead tracePower)
    (scalar_table C c main f S π hπ hn hd x).1

namespace Nonmodular

omit [Nontrivial N.V] in
include ok price in
set_option maxHeartbeats 1200000 in
theorem path_paid (R : N.Restriction) (B : R.child.Chief) {δ k : ℕ}
    (e : B.activeSlots → ℕ) (he : ∏ i, e i ≤ δ)
    (hi : ∀ i, Simple.minIndex (B.movingType i) ≤ (e i ^ 2)^k)
    (hp : ¬ p ∣ Nat.card N.action.left.range) (x : R.child.VectorPair) :
    let _ := R.child.dimension_pos_iff.mp R.positive
    let _ := Fintype.ofFinite (Whole B c main (orbits B))
    let L := entries B c main e he hi scalarCoefficient tracePower traceCoefficient_pos
      (R.coprime_image hp)
      (reuse B c main e he hi scalarCoefficient tracePower (suppliedTests B c main f e he hi))
    x.Good (value T D B c main h5 x L) ∧
    ledger T D B c main h5 x L ≤ LogSquaredBudget
      (rowA (GI.LogSquared.Whole.priceA params a w g D.fee) 0)
      (rowB (13 * GI.LogSquared.Whole.priceB params b u v g l) (power k scalarCoefficient tracePower))
      (envelope R.child (2*N.dimension+δ+1)) d := by
  let _ := R.child.dimension_pos_iff.mp R.positive
  let _ := Fintype.ofFinite (Whole B c main (orbits B))
  apply paid T D price ok
  simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul]
  exact (solved_path c main f R B e he hi hp x).1

end Nonmodular
end Native
end
end GI.LogSquared.Coordinates
