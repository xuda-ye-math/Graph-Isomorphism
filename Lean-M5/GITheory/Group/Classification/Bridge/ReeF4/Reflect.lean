import GITheory.Group.Height.Outer.Geck.Weyl.Scale

/-!
# The simple Weyl element exchanges opposite root groups

On a nonaxial string, reversing the order of coordinates introduces
alternating signs. The two axial roots and their Cartan coefficients
are treated separately. All identities hold in arbitrary characteristic.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

private theorem signed_step (a : E) (f : ℕ → E) {p : ℕ} (hp : p ≤ 3) :
    (-1:E)^p * binomialStep a p f =
      binomialStep (-a) p (fun j => (-1:E)^j * f j) := by
  interval_cases p <;> norm_num [binomialStep,Nat.choose] <;> ring

private theorem string_swap {n p : ℕ} {r : ℕ → ι} (h : RootString P i n r)
    (hp : p ≤ n) (a : E) (x : Index b → E) :
    weyl i 1 (positive i a x) (.inr (r p)) =
      negative i (-a) (weyl i 1 x) (.inr (r p)) := by
  rw [h.weyl_at hp, Units.val_one, one_zpow, one_mul, h.positive_at (Nat.sub_le n p),
    h.negative_at hp, signed_step _ _ ((Nat.sub_le n p).trans h.bound)]
  apply binomialStep_congr
  intro j hj
  rw [h.weyl_at (Nat.sub_le n j), Nat.sub_sub_self (hj.trans (Nat.sub_le n p)),
    Units.val_one, one_zpow, one_mul]

private theorem reflected_total (x : Index b → E) :
    total i (weyl i 1 x) = -total i x := by
  have h : total i (weyl i 1 x) = total i x - 2 * total i x := by
    conv_lhs => unfold total
    simp_rw [weyl_cartan, mul_sub, mul_ite, mul_zero]
    rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    norm_num [total]
  rw [h]
  ring

private theorem reflected_axis (a : E) (x : Index b → E) :
    weyl i 1 (positive i a x) (.inr i) = negative i (-a) (weyl i 1 x) (.inr i) := by
  have h (y : Index b → E) : negative i (-a) y (.inr i) = y (.inr i) := by
    rw [negative, mul_apply_eq_comp, mul_apply_eq_comp, flip_right]
    change step i (-a) (flip b E y) (.inr (P.reflectionPerm i i)) = y (.inr i)
    rw [step_opposite]
    exact congrArg (fun k => y (.inr k)) (P.indexNeg.neg_neg _)
  rw [h, weyl_axis, weyl_axis, show positive i a x = step i a x from rfl, step_opposite]

private theorem reflected_opposite (a : E) (x : Index b → E) :
    weyl i 1 (positive i a x) (.inr (P.reflectionPerm i i)) =
      negative i (-a) (weyl i 1 x) (.inr (P.reflectionPerm i i)) := by
  have h (y : Index b → E) : flip b E y (.inr (P.reflectionPerm i i)) = y (.inr i) :=
    congrArg (fun k => y (.inr k)) (P.indexNeg.neg_neg _)
  have h' (t : E) (y : Index b → E) : positive i t y (.inr i) =
      y (.inr i) + t * total i y + t^2 * y (.inr (P.reflectionPerm i i)) := by
    change step i t y (.inr i) = _
    simp [step]
  have ht (y : Index b → E) : total i (flip b E y) = total i y := rfl
  rw [weyl_other, h', negative, mul_apply_eq_comp, mul_apply_eq_comp, h, h', ht, h,
    flip_right, weyl_other, reflected_total, weyl_axis, Units.val_one, inv_one]
  ring

theorem weyl_swap (a : E) : weyl i 1 * positive i a = negative i (-a) * weyl i 1 := by
  apply LinearEquiv.ext
  intro x
  funext k
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  rcases k with j | k
  · rw [weyl_cartan, positive_left, negative_left, weyl_cartan, weyl_axis,
      show total i (positive i a x) = _ from total_step i a x, Units.val_one]
    split <;> ring
  by_cases hk : k = i.val
  · subst k
    exact reflected_axis i a x
  by_cases ho : k = P.reflectionPerm i i
  · subst k
    exact reflected_opposite i a x
  have hi : LinearIndependent ℤ ![P.root i,P.root k] := by
    apply IsReduced.linearIndependent P (Ne.symm hk)
    intro he
    apply ho
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply_self, he, neg_neg]
  obtain ⟨r,hr,hp,_⟩ := rootString_exists hi
  simpa only [hp] using string_swap i hr (Nat.le_add_right _ _) a x

end GI.Geck.Bruhat
end
