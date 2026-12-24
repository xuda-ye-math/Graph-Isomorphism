import GITheory.LogSquared.Positions.Cutoff

/-!
# Fourteen vectors using only the solvability of finite simple outer groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}

variable [Finite E]

theorem Critical.fourteen (c : Critical p) (hs : Simple.OuterSolvable.{0}) :
    Sees p 14 :=
  c.cutoff (b := 0) (fun S _ _ _ _ _ => hs S) le_rfl (by decide)

theorem fourteen (hs : Simple.OuterSolvable.{0}) : PrimeTest 14 := by
  apply prime_of_critical _ (by decide)
  intro r _ T _ _ _ V _ _ _ L q hq
  exact hq.fourteen hs

end Test

theorem tuple_of_outer {E V : Type} [Field E] [Finite E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (hs : Simple.OuterSolvable.{0}) :
    TupleTest 14 E V := Test.tuple_of_prime (Test.fourteen hs) (by decide)

theorem Named.fourteen_of_outer {G I : Type} [Group G] (A : Named G I)
    [∀ i, Finite (A.E i)] (hs : Simple.OuterSolvable.{0}) : A.Fourteen :=
  A.fourteen_of_prime (Test.fourteen hs)

end GI.LogSquared.Positions
end

