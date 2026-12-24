import GIReduce.LogSquared.Positions.TreeDualTraceComparison
import GIReduce.LogSquared.Positions.StackRows
import GITheory.Position.Batches.Ordinary.Normalize

/-! # Stack a projective subspace comparison on an arbitrary embedded subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.NamedRows
open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Module GI.LogSquared.Models
open scoped GI.LogSquared.Positions.Mixed.Stack

variable {p r n k : ℕ} [Fact p.Prime] {Y H : Type} [Group H]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V]
    {A : RootFamily p r}

structure Input (A : RootFamily p r) (Y H : Type) [Group H] where
  incl : H →* Full A.T Y
  injective : Function.Injective incl
  seeds : Seeds H
  solvable : Group.IsSolvable (perm incl).toPerm.range

variable (s : Input A Y H) (ρ : ProjectiveRight F H V)
    (b : Basis (Fin n) F V)

variable (x y : Stack.Rows F V k)

def labels := mixedSet (Stack.action (Fin k → F) (Ordinary.normalize ρ))
  (End F (Fin k → F)) x y

def job : Cyclic (ZMod p) (Full A.T Y) (finrank (ZMod p) F * (k*n))
    (Stack.Reply (labels ρ x y)) := by
  let _ := Module.Finite.of_basis b
  exact {
    H := H
    incl := s.incl
    injective := s.injective
    seeds := s.seeds
    F := F
    V := Stack.Rows F V k
    C := End F (Fin k → F)
    task := Stack.context (Fin k → F) (Ordinary.normalize ρ) (Ordinary.lift_one ρ)
    x := x
    y := y
    size := congrArg (finrank (ZMod p) F * ·) (Stack.dimension b k)
    restore := id }

omit [Finite F] in
theorem job_range (h : Function.Injective x) (g : Function.Injective y) :
    labels ρ x y = {u | ρ.subspaces.act x.range u = y.range} := by
  refine (Stack.exact_set (Ordinary.normalize ρ) x y h g).trans ?_
  ext u
  exact (congrArg (fun W => W = y.range) (Ordinary.normalize_subspaces ρ u x.range)).to_iff

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.NamedRows
end
