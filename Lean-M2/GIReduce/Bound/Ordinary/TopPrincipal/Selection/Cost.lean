import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Trace
import GIReduce.Bound.Ordinary.Elementary.SlotWeight

/-!
# Actual automorphism costs of the selected perfect factors

The index of the full packed action admits a bound using the product of
the actual local automorphism orders. The permutation of factors is paid
separately. The abelian steps have their own allowance and are excluded
from the source weight.
-/

namespace GI.Vector.Affine.Frame

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {a R : ℕ}

namespace SlotFamily

variable (S T : SlotFamily N)

noncomputable def width (i : S.I) := Source.width (S.T i)

noncomputable def orders := ∏ i, Nat.card (MulAut (S.T i))

noncomputable def fee (b : ℕ) :=
  abelianCap N.dimension ^ b * ((Fintype.card S.I).factorial * S.orders)

theorem orders_le : S.orders ≤ 2 ^ (∑ i, S.width i) := by
  rw [orders,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => ?_)
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))

theorem orders_append : (S.append T).orders = S.orders * T.orders := by
  change (∏ i : S.I ⊕ T.I, Nat.card (MulAut ((S.append T).T i))) = _
  rw [Fintype.prod_sum_type]
  rfl

theorem fee_append (b c : ℕ) : S.fee b * T.fee c ≤ (S.append T).fee (b+c) := by
  unfold fee
  rw [card_append,orders_append,pow_add,mul_mul_mul_comm,mul_mul_mul_comm
    (Fintype.card S.I).factorial]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)))

theorem fee_empty (N : Frame.{0,0} p P d) (b : ℕ) :
    (empty N).fee b = abelianCap N.dimension ^ b := by
  have ho : (empty N).orders = 1 := by
    change (∏ i : Empty, Nat.card (MulAut ((empty N).T i))) = 1
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
  rw [fee,ho,show Fintype.card (empty N).I = 0 from Fintype.card_empty,
    Nat.factorial_zero,one_mul,mul_one]

end SlotFamily

namespace PerfectLayer

variable [DecidableEq P] [Nontrivial N.V] (u : N.PerfectLayer K)
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)

theorem family_orders (i : u.Index) :
    (u.family he hs).orders = Nat.card (MulAut (u.w.image i)) ^ u.w.points.length := by
  change (∏ j : u.Index, Nat.card (MulAut (u.w.factor j))) = _
  have e (j : u.Index) : Nat.card (MulAut (u.w.factor j)) =
      Nat.card (MulAut (u.w.image i)) :=
    Nat.card_congr (MulAut.congr (((u.w.factorEquiv j).symm.trans
      (u.w.factorEquiv i)).trans (u.w.asImage i))).toEquiv
  simp only [e,Finset.prod_const,Finset.card_univ,u.rows]

theorem advance_fee (h : Simple.ExceptionalAut.{0} d a) :
    (u.advance (R := R) he hs h).quotient.map.ker.index ≤ (u.family he hs).fee 0 := by
  have hl := (u.advance_info (R := R) he hs h).1
  let i := u.w.label 1
  rw [LayerMap.index,hl,← Subgroup.index_ker,SlotFamily.fee,pow_zero,one_mul,u.family_orders he hs i,
    show Fintype.card (u.family he hs).I = u.w.points.length from u.rows,mul_comm]
  exact u.index_le i

end PerfectLayer

theorem StepSelection.fee {A : N.Advance K a R} {S : SlotFamily N} {b : ℕ}
    (s : StepSelection A S b) : A.quotient.map.ker.index ≤ S.fee b := by
  cases s with
  | abelian u he =>
    rw [LayerMap.index,SlotFamily.fee_empty,pow_one]
    exact u.action_size he
  | perfect u he hs h => exact u.advance_fee he hs h

theorem SelectionTrace.fee {B : N.Packing K a R} {S : SlotFamily N} {b : ℕ}
    (s : SelectionTrace B S b) : B.map.ker.index ≤ S.fee b := by
  induction s with
  | finish he h =>
    rw [SlotFamily.fee_empty,pow_zero]
    change (1 : N.G →* Equiv.Perm (Fin 0)).ker.index ≤ 1
    simp
  | @prepend instV instP K he hs A B S T b c s t ih =>
    change (direct A.quotient.map B.map).ker.index ≤ _
    rw [direct_ker]
    exact Subgroup.index_inf_le.trans ((Nat.mul_le_mul s.fee ih).trans (S.fee_append T b c))

theorem Selection.fee {B : N.Packing K a R} (s : Selection B) :
    B.map.ker.index ≤ abelianCap N.dimension ^ s.abelian *
      (Fintype.card s.family.I).factorial * 2 ^ (∑ i, s.family.width i) := by
  rw [mul_assoc]
  exact s.trace.fee.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s.family.orders_le))

end GI.Vector.Affine.Frame
