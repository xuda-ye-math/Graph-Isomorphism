import GIReduce.Bound.Ordinary.TopPrincipal.Formal.WideBuilder

/-!
# Field degree and assembly of a homogeneous model

The field basis may be supplied directly. A finite extension of the
commuting field of degree at most the dimension has prime degree at
most its square. Both the selected and independent charge interfaces
use the same tensor projections and genuine stabilizer actions.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k a b budget bound : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Finite F] [DecidableEq F]
    [Algebra (ZMod p) F] [Algebra N.powerBase.K F]

omit [DecidableEq P] [DecidableEq F] in
theorem prime_degree [IsScalarTower (ZMod p) N.powerBase.K F] (hn : 0 < N.dimension)
    (he : finrank N.powerBase.K F ≤ N.dimension) :
    finrank (ZMod p) F ≤ N.dimension^2 := by
  have h : 0 < finrank N.powerBase.K N.V := by
    rw [← N.powerBase.dim_mul] at hn
    exact Nat.pos_of_mul_pos_left hn
  have h' : finrank (ZMod p) N.powerBase.K ≤ N.dimension :=
    (Nat.le_mul_of_pos_right _ h).trans_eq N.powerBase.dim_mul
  rw [← finrank_mul_finrank (ZMod p) N.powerBase.K F,pow_two]
  exact Nat.mul_le_mul h' he

namespace Decomposition.Scheme

variable {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)

def assembleWide (basis : Basis (Fin k) (ZMod p) F) (degree : k ≤ budget)
    (labels : ∀ i, WideLabel (S.family.actionOver hk i) bound)
    (setup : ℕ) (hs : setup ≤ budget) : WideModel N bound budget where
  E := F
  degree := k
  basis := basis
  degree_le := degree
  family := S.family
  count := hk
  label := labels
  setup := setup
  setup_le := hs

def assembleSelected {A : N.Packing N.initial a b} (basis : Basis (Fin k) (ZMod p) F)
    (degree : k ≤ budget) (labels : ∀ i, LabelModel A (S.family.actionOver hk i))
    (setup : ℕ) (hs : setup ≤ budget) : Model A budget where
  E := F
  degree := k
  basis := basis
  degree_le := degree
  family := S.family
  count := hk
  label := labels
  setup := setup
  setup_le := hs

variable [IsScalarTower (ZMod p) N.powerBase.K F] (hn : 0 < N.dimension)
    (he : finrank N.powerBase.K F ≤ N.dimension) (hb : N.dimension^2 ≤ budget)

def wideFinite (labels : ∀ i, WideLabel (S.family.actionOver hk i) bound)
    (setup : ℕ) (hs : setup ≤ budget) : WideModel N bound budget :=
  S.assembleWide hk (finBasis (ZMod p) F) ((prime_degree hn he).trans hb) labels setup hs

def selectedFinite {A : N.Packing N.initial a b}
    (labels : ∀ i, LabelModel A (S.family.actionOver hk i))
    (setup : ℕ) (hs : setup ≤ budget) : Model A budget :=
  S.assembleSelected hk (finBasis (ZMod p) F) ((prime_degree hn he).trans hb) labels setup hs

end Decomposition.Scheme
end GI.Vector.Coordinates
