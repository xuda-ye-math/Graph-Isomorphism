import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Chief.Chain
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Tables

/-!
# Principal transport with two scans

The additional inspection charge occurs once before the grid.
Both scans retain their own measured counts. The multiplicity of
the local engine is still just the area of the final grid.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService.Chief

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.TopPrincipal GI.Vector.Affine.Frame.ChiefRoute

def extraWork := Perfect.raise ⟨0,13⟩ 33

variable {d p a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {q : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j) (T : Tables.Reduction r d)
    (L : Ledger N a R N.dimension)

include hz in
theorem extra_bound : L.extra ≤ extraWork.eval (Scales.mk d).F j.measure := by
  rw [extraWork, Perfect.raise_eval, Monomial.eval, pow_zero, one_mul]
  have hs := hz.large
  have h₂ : 2 ≤ (j.single hd).measure := (by decide : 2 ≤ 16).trans hs
  have hm : Fintype.card P ^ 2 ≤ (j.single hd).measure ^ 12 :=
    (Nat.pow_le_pow_left hz.degree 2).trans_eq (pow_mul _ 6 2).symm
  have h₁ := Size.one (le_trans (by decide : 1 ≤ 2) h₂)
  have hu := Size.plus h₂ hm h₁
  have h := Size.plus h₂ (Size.plus h₂ (Size.plus h₂ hm hu) (Size.mul hm hu)) (Size.mul hm hm)
  exact L.bound.trans ((Size.mul hz.dimension h).trans (Nat.pow_le_pow_left (j.single_size hd) _))

variable (x : N.VectorPair) (A : Last F q L.tally.result.last)

def run : F.ShortProgram q N.Raw :=
  let C := L.tally.result.last
  .charge L.extra <| .charge (L.tally.charge + C.gridCharge (j.single hd).measure) <|
    ((C.batch x.source x.target).substitute A).bind fun M =>
      (finish hg hz ht H T C M).bind fun z => .done z.data

theorem confined (ha : ∀ z, Confined (A z)) : Confined (run hg hz ht H T L x A) := by
  unfold run
  rw [Confined, Confined]
  apply Confined.bind (Confined.substitute _ ha)
  intro M
  exact (Confined.grid T hg hz ht H _ M).bind (fun _ => True.intro)

variable (f : F.ShortAnswers q)

theorem valid (hs : N.action.Simple) (hT : T.Correct) (hp : T.Priced)
    (hA : ∀ y, ValidShort f (A y) → y.Good ((A y).run f))
    (hf : ValidShort f (run hg hz ht H T L x A)) :
    x.Good ((run hg hz ht H T L x A).run f) := by
  let C := L.tally.result.last
  simp only [ValidShort,run,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hm : C.GoodGrid x.source x.target (((C.batch x.source x.target).substitute A).run f) := by
    rw [Query.run_substitute]
    apply C.batch_exact
    intro y hy
    exact hA y fun u hu => hf u (List.mem_append_left _ (by
      rw [Query.requests_substitute]
      exact List.mem_flatMap.mpr ⟨y,hy,hu⟩))
  simp only [run,Query.run,Query.run_bind]
  exact finish_good hg hz ht H T C _ f hT hp hs x hm
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem priced {u v : Monomial} (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (run hg hz ht H T L x A).localCost f ≤
      (extraWork.plus (principalWork r u)).eval (Scales.mk d).F j.measure ∧
    ((run hg hz ht H T L x A).requests f).length ≤
      (principalCalls r v).eval (Scales.mk d).P j.measure := by
  let C := L.tally.result.last
  let w := C.batch x.source x.target
  let M := (w.substitute A).run f
  obtain ⟨hw,hc,_⟩ := C.batch_bound x.source x.target (Query.induced A f) hz
  have hw' := (Query.map_sum_le (w.requests (Query.induced A f))
    (fun y => (A y).localCost f) _ (fun y _ => (hA y).1)).trans
    (Nat.mul_le_mul_right _ hc)
  have hc' := (Query.flatMap_length_le (w.requests (Query.induced A f))
    (fun y => (A y).requests f) _ (fun y _ => (hA y).2)).trans
    (Nat.mul_le_mul_right _ hc)
  obtain ⟨htw,htc⟩ := finish_priced hg hz ht H T C M f hp
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [run,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    apply Nat.add_le_add (extra_bound hz L)
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    apply Nat.add_le_add (setup_bound hz R L.tally)
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    rw [Monomial.product_eval,Query.localCost_substitute,Nat.eq_zero_of_le_zero hw,zero_add]
    exact Nat.add_le_add (hw'.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htw
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)
  rw [Monomial.product_eval,Query.requests_substitute]
  exact Nat.add_le_add (hc'.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htc

end GI.Faithful.Ordinary.Frame.Raised.TopService.Chief
