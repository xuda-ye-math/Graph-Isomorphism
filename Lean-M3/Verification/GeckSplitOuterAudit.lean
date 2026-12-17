import GITheory.Group.Height.Outer.Geck.Split
import GITheory.Group.Height.Outer.Restricted

/-!
# Independent checks of split exceptional groups

The collection argument is tested over arbitrary fields before
specializing the finite-field estimate. The quotient by the inner
automorphisms and the numerical height bound are both expanded.
-/

namespace GI.Verify.GeckSplitOuter

open RootPairing GI.Geck GI.Geck.Bruhat GI.Height.OuterBudget

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] (b : P.Base)
    (K : Type) [Field K]

theorem chart :
    Function.Injective (fun g : (splitDatum b K).U =>
      fun i : {i // b.IsPos i} => (frame b K i).read g.val) :=
  upperMap_injective b K

theorem cell (g : Rep b K) (hg : g ∈ group b K) :
    ∃ u ∈ (splitDatum b K).U, ∃ n ∈ monomial b K, ∃ v ∈ (splitDatum b K).U,
      g = u * n * v := split_cells b K (split_support b K) g hg

local instance {T : Type} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

theorem height [Finite K] {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    (hb : SplitType b) (p : group b K →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (group b K))
    (D : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range)) :
    GI.Height.height D ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card T)) := by
  rw [← GI.Height.volume.simple T]
  exact low_iff.mp (Low.of_split
    ⟨ι,M,N,inferInstance,inferInstance,inferInstance,P,inferInstance,b,hb,K,
      inferInstance,inferInstance,p,hp,hk⟩) D

#print axioms GI.Geck.Bruhat.lie_e_f_ne
#print axioms adjoint_root_of_ne
#print axioms Frame.root_eq
#print axioms Frame.cancel
#print axioms upper_induction
#print axioms chart
#print axioms split_bruhat
#print axioms cell
#print axioms split_low_of_coordinates
#print axioms split_small
#print axioms Low.of_split
#print axioms height
#print axioms Estimates.of_diagram

end GI.Verify.GeckSplitOuter
