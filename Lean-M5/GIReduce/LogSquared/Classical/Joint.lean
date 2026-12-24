import GIReduce.LogSquared.Classical.Charged
import GIReduce.LogSquared.Classical.Rows
import GIReduce.LogSquared.Classical.Table

/-!
# The three operation counts for the same output

The lift table determines the action used in the short-vector scan.
The returned covector starts the orbit search. Both spanning lists
are supplied explicitly. The dialogue does not assume an equality
oracle for matrices, maps or subspaces.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module GI.FiniteAlgebra
open scoped MatrixGroups

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def matrixEq [DecidableEq V] {w : List V} (hw : Spans K w) :
    DecidableEq (V ≃ₗ[K] V) :=
  fun f g => if he : ∀ x ∈ w, f x = g x then
    isTrue (LinearEquiv.ext fun x => DFunLike.congr_fun
      (LinearMap.ext_on (f := f.toLinearMap) (g := g.toLinearMap) hw
        (fun y hy => he y hy)) x)
  else isFalse (fun h => he (fun x _ => DFunLike.congr_fun h x))

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] [DecidableEq K] [FiniteDimensional K V]
    {n : ℕ} {J : Subgroup (MulAut PSL(n+2,F))}
    {hJ : Simple.inner PSL(n+2,F) ≤ J} {Q : ProjectiveRight K J V}
    {v : List V} {forms : List (Dual K V)}

def SelectionCost (hJ : Simple.inner PSL(n+2,F) ≤ J) (Q : ProjectiveRight K J V)
    (table : List SL(n+2,F)) (l : Dual (ZMod p) F) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (field : Sums.Enumeration F) (prime : Sums.Enumeration (ZMod p))
    (hv : Spans K v) (hf : Spans K forms) (x : Dual K V) : Prop :=
  let _ := formEq hv
  let _ := matrixEq hf
  ∃ r, Recovers (dualAction Q) (innerMap hJ) table r ∧
    Counted (Sums.service r) (Sums.select l (Sums.directions field) prime e forms)
      (some x) (forms.length*(6*(finrank K V)^6+1))

theorem three_counts (hn : 1 ≤ n) (hp : (p : K) ≠ 0)
    (hh : 2 ≤ finrank K V) (hi : InnerIrreducible Q (innerMap hJ))
    (hs : Splits (dualAction Q) (innerMap hJ)) (table : Sums.Enumeration SL(n+2,F))
    (field : Sums.Enumeration F) (prime : Sums.Enumeration (ZMod p))
    {l : Dual (ZMod p) F} (hl : l 1 = 1) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (hv : Spans K v) (hf : Spans K forms) {s : List J} (hg : listGroup s = ⊤) :
    ∃ x t, covectors hn hs table.full l e hv forms s (finrank K V) = some (x,t) ∧
      x ≠ 0 ∧ Listed (dualAction Q) x ((finrank K V)^42) t ∧
      SelectionCost hJ Q table.items l e field prime hv hf x ∧
      SearchCost Q v s ((finrank K V)^42) x t := by
  let _ := formEq hv
  let _ := matrixEq hf
  let _ := perfect_cover F hn
  obtain ⟨x,t,ht,hx,hlist,hsearch⟩ := covectors_charged hn hp hh hi hs table.full hl e hv hf hg
  refine ⟨x,t,ht,hx,hlist,?_,hsearch⟩
  have he : table.items.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun g => List.mem_toFinset.mpr (table.full g)
  have hlen := List.toFinset_card_of_nodup table.distinct
  rw [he,Finset.card_univ] at hlen
  obtain ⟨r,hr,_⟩ := recovers _ _ hs table.items table.full hlen.symm
  have hr' := unique hr.1 (reader_spec hs table.full)
  subst r
  refine ⟨_,hr,?_⟩
  have hd := Subspace.dual_finrank_eq (K := K) (V := V)
  have hdim : 2 ≤ finrank K (Dual K V) := hd.symm ▸ hh
  have : Nontrivial (Dual K V) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hir := (aligned_lift (dual_irreducible Q _ hi) hr.1).1
  have h := Sums.select_spec l (Sums.directions field) prime e hn hp _ (not_trivial hir hdim) forms
  rw [hd] at h
  simp only [covectors,construct,Option.map_eq_some_iff,Prod.mk.injEq] at ht
  obtain ⟨y,hy,rfl,_⟩ := ht
  exact h.replace hy

end GI.LogSquared.Classical.Natural

