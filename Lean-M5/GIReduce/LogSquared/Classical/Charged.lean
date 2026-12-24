import GIReduce.LogSquared.Classical.Exploration

/-!
# The search dialogue for the actual list of dual lines

The charge counts requests for products, inverses and scalar minor
tests. It excludes the preliminary lift, selection of the initial
covector, and the final evaluation of the list of representatives.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module GI.FiniteAlgebra Submodule
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ} {J : Subgroup (MulAut PSL(n+2,F))}
    {hJ : Simple.inner PSL(n+2,F) ≤ J} {Q : ProjectiveRight K J V}
    {table : List SL(n+2,F)} {v : List V}

def SearchCost (Q : ProjectiveRight K J V) (v : List V) (s : List J)
    (b : ℕ) (x : Dual K V) (t : List (Dual K V)) : Prop :=
  ∃ r, Minors.Checked Q x (Minors.rounds v s b) r
    (b * Minors.roundPrice b s.length v.length) ∧
    r.length ≤ b ∧ readLines (dualAction Q) x r = t

theorem covectors_charged (hn : 1 ≤ n) (hp : (p : K) ≠ 0)
    (hh : 2 ≤ finrank K V) (hi : InnerIrreducible Q (innerMap hJ))
    (hs : Splits (dualAction Q) (innerMap hJ)) (hall : ∀ g, g ∈ table)
    {l : Dual (ZMod p) F} (hl : l 1 = 1) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (hv : Spans K v) {forms : List (Dual K V)} (hf : Spans K forms)
    {s : List J} (hg : listGroup s = ⊤) :
    ∃ x t, covectors hn hs hall l e hv forms s (finrank K V) = some (x,t) ∧
      x ≠ 0 ∧ Listed (dualAction Q) x ((finrank K V)^42) t ∧
      SearchCost Q v s ((finrank K V)^42) x t := by
  let _ := formEq hv
  obtain ⟨x,t,ht,hx,hlst,hc⟩ := covectors_spec hn hp hh hi hs hall hl e hv hf hg
  refine ⟨x,t,ht,hx,hlst,?_⟩
  have h := Minors.rounds_spec Q x hv hx hc s ((finrank K V)^42)
  refine ⟨_,h,?_⟩
  simp only [covectors,construct,Option.map_eq_some_iff,Prod.mk.injEq] at ht
  obtain ⟨y,_,rfl,rfl⟩ := ht
  exact ⟨by simpa only [readLines,List.length_map] using hlst.1,rfl⟩

end GI.LogSquared.Classical.Natural

