import Isomorphism.LogSquared.Stack
import GIReduce.LogSquared.Positions.TreeRoute

/-!
# Scalar comparisons with a bounded order test and no endpoint-rank recursion
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Positions.Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)


variable [Finite F] [DecidableEq F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F)

variable (t : ℕ)

/-- Only a large product acting on a proper, nonzero subspace can recurse. -/
def fromLarge (solve : Nonempty (Heavy A w u) → Large D M n r t) :
    (D.node M h s b x y).Result :=
  fromCyclic D M h main s b x y field (fun hn => cyclicRoute D M h b t (solve hn))

def fromSmall (hs : labelCount D ≤ 2^scanBits A w r t) :
    (D.node M h s b x y).Result :=
  fromLarge D M h main s b x y field t (fun _ => affordable D M t hs)

def fromNarrow (hr : r ≤ t) : (D.node M h s b x y).Result :=
  fromSmall D M h main s b x y field t (le_of_not_gt fun hl =>
    hr.not_gt (large_scan D h t hl).1)

end Chart
end GI.LogSquared.Positions.Mixed
end
