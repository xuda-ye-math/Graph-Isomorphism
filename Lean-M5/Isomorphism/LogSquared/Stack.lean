import Isomorphism.LogSquared.Light
import GIReduce.LogSquared.Positions.StackEmpty

/-!
# The remaining cyclic comparisons on the independent heavy factors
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

def withoutHeavy [IsEmpty (Heavy A w u)] : (D.node M h s b x y).Result :=
  fromHeavy D M h main s b x y (fun _ _ => emptyProduct D M b _ _) field

def fromCyclic (solve : Nonempty (Heavy A w u) → Stack.Cyclic (productAction D M) n) :
    (D.node M h s b x y).Result := by
  by_cases hn : Nonempty (Heavy A w u)
  · exact fromHeavy D M h main s b x y (stackService D M b x (solve hn) r) field
  · letI : IsEmpty (Heavy A w u) := not_nonempty_iff.mp hn
    exact withoutHeavy D M h main s b x y field

end Chart
end GI.LogSquared.Positions.Mixed
end
