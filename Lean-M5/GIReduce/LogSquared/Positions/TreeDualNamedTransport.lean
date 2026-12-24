import GIReduce.LogSquared.Positions.TreeDualNamedBases

/-! # Ordinary projective transport from explicit spanning rows without a full-product hypothesis -/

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

variable [DecidableEq F] (U W : Submodule F V)

/-- The counted quantity is the nested trace of the cyclic call. Reading the
two arrays, row reduction and encoding the return are separate local work. -/
def transport :=
  run s ρ b main c f (standardBasis b U) (standardBasis b W)

theorem transport_rows (x y : List V) (hx : rowSpan F x = U) (hy : rowSpan F y = W) :
    transport s ρ b main c f U W =
      run s ρ b main c f (explicitBasis b U x hx) (explicitBasis b W y hy) := by
  rw [explicitBasis_eq,explicitBasis_eq]
  rfl

theorem transport_joint :
    let z := transport s ρ b main c f U W
    answers z.answer = {g | ρ.subspaces.act U g = W} ∧ BudgetTest.Short z.answer ∧
      z.cost ≤ 2^(comparisonRate threshold highThreshold * (A.widthSum+r^2+1)) *
        (finrank (ZMod p) F * n^2 + 2)^184 := by
  intro z
  exact ⟨z.sound,z.short,z.bound⟩

theorem list_joint (x y : List V) :
    let z := run s ρ b main c f (explicitBasis b (rowSpan F x) x rfl)
      (explicitBasis b (rowSpan F y) y rfl)
    answers z.answer = {g | ρ.subspaces.act (rowSpan F x) g = rowSpan F y} ∧
    BudgetTest.Short z.answer ∧ z.cost ≤ allowance A (finrank (ZMod p) F) n := by
  intro z
  exact ⟨z.sound,z.short,z.bound⟩

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.NamedRows
end
