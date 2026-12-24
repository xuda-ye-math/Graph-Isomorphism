import GIReduce.LogSquared.Positions.TreeDualNamedRows

/-! # Return the entire transporter on the original group together with its nested call count -/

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

variable (s : Input A Y H) (ρ : ProjectiveRight F H V)
    (b : Basis (Fin n) F V)

variable [Fintype Y] [DecidableEq Y] (main : CFSG) (c : CoverFacts) (f : PolarFacts)

def Input.fromList [DecidableEq H] [Finite H]
    (incl : H →* Full A.T Y) (inj : Function.Injective incl)
    (sol : Group.IsSolvable (perm incl).toPerm.range)
    (l : List H) (top : listGroup l = ⊤) : Input A Y H where
  incl := incl
  injective := inj
  seeds := ⟨compressGenerators l,(listGroup_compressGenerators l).trans top,
    (compressWith_order groupMember_spec l).trans (Subgroup.card_le_card_group _)⟩
  solvable := sol

structure Counted (L : Set H) (limit : ℕ) extends Stack.Reply L where
  cost : ℕ
  bound : cost ≤ limit

def allowance (A : RootFamily p r) (e n : ℕ) :=
  2^(comparisonRate threshold highThreshold * (A.widthSum+r^2+1)) * (e*n^2+2)^184

variable {U W : Submodule F V}

def matched (x : Basis (Fin k) F U) (y : Basis (Fin k) F W) :
    Counted {g | U.map (ρ.act g).toLinearMap = W} (allowance A (finrank (ZMod p) F) n) := by
  let j := job s ρ b (Stack.frame x) (Stack.frame y)
  have solv : Group.IsSolvable (perm j.incl).toPerm.range := s.solvable
  let z := (A.compare j solv main c f).result
  have he : answers z.answer = {g | U.map (ρ.act g).toLinearMap = W} := by
    refine z.sound.trans ?_
    have w := job_range ρ (Stack.frame x) (Stack.frame y)
      (Stack.frame_injective _) (Stack.frame_injective _)
    rw [Stack.frame_range,Stack.frame_range] at w
    exact w
  refine ⟨⟨z.answer,he,z.short⟩,A.comparisonCost j solv main c f,?_⟩
  apply (A.comparison_bound j solv main c f).trans
  unfold allowance
  rw [pow_two n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Stack.rank_le x b))) _) _)

def run (x : IndexedBasis F U) (y : IndexedBasis F W) :
    Counted {g | U.map (ρ.act g).toLinearMap = W} (allowance A (finrank (ZMod p) F) n) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases eq : i = j
  · subst j
    exact matched s ρ b main c f x y
  exact ⟨⟨none,(Stack.different x ρ y eq).symm,fun _ h => by contradiction⟩,0,Nat.zero_le _⟩

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.NamedRows
end
