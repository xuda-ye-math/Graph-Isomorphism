import GIReduce.Position.Budget.Input

/-!
# Solving the independent product by induced orbit tables

Every orbit action factors through the position permutation group.
Any sound orbit dialogue and its intersection replies give the full
generator coset for the aligned branch. Nothing is enumerated over all
elements of the batch group in this reduction.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction


variable {F V C : Type*} {H : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)
  [Finite M] [Finite X] (hs : listGroup s = ⊤) (hx : ∀ i, i ∈ xs)
  (hn : xs.length = Nat.card X) (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)
  (hd : xs.Nodup)
  (a : E.Archive w t xs s x y hu hc)

open Tables

variable {d m : ℕ} (R : Faithful.Numbered d m (D.batchGroup M U × Y))

theorem input_orbit (i : Fin (E.input w t xs s x y hu hc hs hx hn hl hd a).rows) :
    let π := positionHom (T := Y) (D.batchMap U w)
    ∃ σ : RightAction π.range (Fin ((E.input w t xs s x y hu hc hs hx hn hl hd a).orbit R i).rows),
      σ.comap π.rangeRestrict = ((E.input w t xs s x y hu hc hs hx hn hl hd a).orbit R i).action := by
  let f := D.batchMap U w
  let p := indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd
  let q := Roster.orbit p.action R.gens R.generated i
  refine ⟨(projectedOrbit t f p q).action,RightAction.ext ?_⟩
  exact funext fun j => funext fun g => projectedOrbit_move t f p q j g

variable {r : Rates} (hdeg : 1 ≤ d)
  (calls : Orbit.Family r R (E.input w t xs s x y hu hc hs hx hn hl hd a))
  (f : ∀ q : r.Request R (E.input w t xs s x y hu hc hs hx hn hl hd a), q.val.Reply)

theorem product_answer (hsol : Orbit.Correct calls f)
    (hv : Orbit.Valid f (Orbit.combine hdeg calls)) {I : Finset X} (hI : I.Nonempty)
    (ht : I.card ≤ t) (g : D.batchGroup M U) (v : Y) :
    (g,v) ∈ answers ((Orbit.combine hdeg calls).run f) ↔
      E.passes x y g v.val (E.extraFor w t .budget) := by
  have he : answers ((Orbit.combine hdeg calls).run f) =
      (E.input w t xs s x y hu hc hs hx hn hl hd a).solutions := (Orbit.correct hdeg calls f hsol hv).1
  rw [he]
  exact E.input_exact w t xs s x y hu hc hs hx hn hl hd a hI ht g v

end GI.Position.Batches.Context.Corrections
