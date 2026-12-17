import GITheory.Group.Classification.Bridge.ReeF4.RankOne
import GITheory.Group.Height.Outer.Geck.Diagram.Commute

/-!
# Rank-one subgroups at nonadjacent nodes commute

The sum of two distinct simple roots is absent precisely when the
corresponding Cartan entry vanishes. Opposite signs give differences
of simple roots, which are absent for every base.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

theorem disconnected_simple (j : b.support) (hij : i ≠ j)
    (hc : b.cartanMatrix i j = 0) (s t : Bool) (u v : E) :
    Commute (simpleElement i s u) (simpleElement j t v) := by
  have hp : P.pairing (source i s) (source j t) = 0 := by
    have h := b.cartanMatrix_apply_eq_zero_iff_pairing.mp hc
    cases s <;> cases t <;> simp only [source, Bool.false_eq_true, ite_false, ite_true,
      P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, h, neg_zero]
  have ha := (b.cartanMatrix_apply_eq_zero_iff hij).mp hc
  apply simple_commute
  · cases s <;> cases t <;> simp only [source, Bool.false_eq_true, ite_false, ite_true,
      P.root_reflectionPerm, P.reflection_apply_self]
    · exact ha
    · rw [← sub_eq_add_neg]
      exact b.sub_notMem_range_root i.property j.property
    · rw [add_comm, ← sub_eq_add_neg]
      exact b.sub_notMem_range_root j.property i.property
    · rw [← neg_add, P.neg_mem_range_root_iff]
      exact ha
  intro he
  have hv := congrArg (P.coroot' (source j t)) he
  rw [map_add, P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, hp, P.pairing_same,
    map_zero] at hv
  omega

end GI.Geck.Bruhat
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Geck Geck.Bruhat
open scoped MatrixGroups

private theorem rankOne_induction {τ : Tag} {K : Type} [Field K] (i : Fin τ.rank)
    (P : Rep (base τ) K → Prop)
    (hg : ∀ s : Bool, ∀ a : K, P (simpleElement (node τ i) s a))
    (hm : ∀ x y, P x → P y → P (x * y)) (g : SL(2,K)) :
    P (ambient τ K (rankOne τ K i g)) := by
  apply upper_lower_induction (fun z => P (ambient τ K (rankOne τ K i z))) _ _ _ g
  · intro a
    rw [(ambient_x _ _ _).mpr (rankOne_x τ K i a)]
    exact hg false a
  · intro a
    rw [(ambient_y _ _ _).mpr (rankOne_y τ K i a)]
    exact hg true a
  · intro x y hx hy
    rw [map_mul, map_mul]
    exact hm _ _ hx hy

theorem rankOne_commute {τ : Tag} {K : Type} [Field K] (i j : Fin τ.rank)
    (hij : i ≠ j) (hc : τ.cartan j i = 0) (g k : SL(2,K)) :
    Commute (rankOne τ K i g) (rankOne τ K j k) := by
  have hd := (cartan_node τ i j).trans hc
  have hn : node τ i ≠ node τ j := fun he => hij ((node τ).injective he)
  have ha : Commute (ambient τ K (rankOne τ K i g)) (ambient τ K (rankOne τ K j k)) := by
    apply rankOne_induction i (fun x => Commute x (ambient τ K (rankOne τ K j k))) _
      (fun _ _ hx hy => hx.mul_left hy) g
    intro s u
    apply rankOne_induction j (Commute (simpleElement (node τ i) s u)) _
      (fun _ _ hx hy => hx.mul_right hy) k
    exact fun t v => disconnected_simple _ _ hn hd s t u v
  apply (ambient τ K).injective
  rw [map_mul, map_mul]
  exact ha

end GI.Simple.GeckBridge
end
