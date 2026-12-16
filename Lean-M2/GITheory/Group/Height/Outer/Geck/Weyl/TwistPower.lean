import GITheory.Group.Height.Outer.Geck.Weyl.Twist

/-!
# Iteration of the diagram-field automorphism

If both coordinate permutations and the field automorphism return after
a common number of steps, the same is true on the generated group. This
also gives the exact compatibility of the rescaling constants along an
orbit of roots.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : K ≃+* K)

omit [Fintype ι] [P.IsReduced] [Finite K] in
theorem action_iterate (n : ℕ) (x : Index b → K) :
    (∀ i, (D.action τ)^[n] x (.inl ((D.base ^ n) i)) = τ^[n] (x (.inl i))) ∧
    (∀ i, (D.action τ)^[n] x (.inr ((D.root ^ n) i)) = τ^[n] (x (.inr i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro i
      rw [pow_succ',Equiv.Perm.mul_apply,Function.iterate_succ_apply',
        D.action_left,ih.1,Function.iterate_succ_apply']
    intro i
    rw [pow_succ',Equiv.Perm.mul_apply,Function.iterate_succ_apply',
      D.action_right,ih.2,Function.iterate_succ_apply']

omit [Fintype ι] [P.IsReduced] [Finite K] in
theorem action_period {n : ℕ} (hd : ∀ i, (D.root ^ n) i = i) (ht : ∀ x, τ^[n] x = x)
    (x : Index b → K) : (D.action τ)^[n] x = x := by
  have hb (i : b.support) : (D.base ^ n) i = i := by
    apply Subtype.ext
    refine Eq.trans ?_ (hd i)
    clear hd ht
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.base_val,ih]
  funext k
  cases k with
  | inl i => simpa only [hb,ht] using (action_iterate D τ n x).1 i
  | inr i => simpa only [hd,ht] using (action_iterate D τ n x).2 i

theorem twist_iterate (n : ℕ) (g : group b K) (x : Index b → K) :
    (D.action τ)^[n] (g.val x) = ((D.twist τ)^[n] g).val ((D.action τ)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact D.twist_spec τ _ _

theorem twist_period {n : ℕ} (hd : ∀ i, (D.root ^ n) i = i) (ht : ∀ x, τ^[n] x = x)
    (g : group b K) : (D.twist τ)^[n] g = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  simpa only [action_period D τ hd ht] using (twist_iterate D τ n g x).symm

def twistFactor (i : ι) : K :=
  (frame b K (D.root i)).read (((frame b K i).twisted D τ).element 1)

theorem twistFactor_ne (i : ι) : twistFactor D τ i ≠ 0 :=
  Frame.change_ne _ _

def twistFactorPower (i : ι) : ℕ → K
  | 0 => 1
  | n+1 => twistFactor D τ ((D.root ^ n) i) * τ (twistFactorPower i n)

theorem twistFactorPower_ne (i : ι) (n : ℕ) : twistFactorPower D τ i n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero (twistFactor_ne _ _ _) ((map_ne_zero τ).mpr ih)

theorem twist_factor (i : ι) (x : K) :
    D.twist τ ⟨_,(frame b K i).element_mem x⟩ =
      ⟨_,(frame b K (D.root i)).element_mem (twistFactor D τ i * τ x)⟩ := by
  rw [twist_frame]
  exact Subtype.ext (Frame.change_element _ _ _)

theorem twist_factor_power (i : ι) (n : ℕ) (x : K) :
    (D.twist τ)^[n] ⟨_,(frame b K i).element_mem x⟩ =
      ⟨_,(frame b K ((D.root ^ n) i)).element_mem (twistFactorPower D τ i n * τ^[n] x)⟩ := by
  induction n with
  | zero => rw [pow_zero,Equiv.Perm.one_apply,twistFactorPower,one_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,twist_factor,pow_succ',Equiv.Perm.mul_apply,
      twistFactorPower,Function.iterate_succ_apply',map_mul,mul_assoc]

theorem twist_factor_period {n : ℕ} (hd : ∀ i, (D.root ^ n) i = i) (ht : ∀ x, τ^[n] x = x)
    (i : ι) : twistFactorPower D τ i n = 1 := by
  have he := twist_factor_power D τ i n 1
  rw [twist_period D τ hd ht,hd,ht,mul_one] at he
  exact (frame b K i).element_injective ((congrArg Subtype.val he).symm)

end GI.Geck.Bruhat
end
