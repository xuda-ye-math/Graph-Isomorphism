import GITheory.Group.Classification.Subset
import GITheory.Bound.Cost.Scale

/-!
# From the almost simple case of Maróti's bound to the local price

This adapter uses the two outputs of the family dispatch in
[Maroti/Assembly/Classification.lean](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/blob/024b9e6b063e6f74f60025cf52f70a0578f1eca0/Maroti/Assembly/Classification.lean).
The predicate for the Mathieu alternative is a parameter. Only its
degree bound is needed, which avoids a dependency on sporadic models.
-/

namespace GI.Simple.Maroti

open Equiv

def bound (n : ℕ) : ℕ :=
  n * ∏ i ∈ Finset.range (Nat.log 2 n), (n - 2 ^ i)

def AlmostSimpleWith {X : Type} (G : Subgroup (Perm X)) (S : Type) [Group S] : Prop :=
  ∃ T : Subgroup (Perm X), T ≤ G ∧ (∀ g ∈ G, ∀ t ∈ T, g * t * g⁻¹ ∈ T) ∧
    IsSimpleGroup T ∧ (∃ a b : T, a * b ≠ b * a) ∧
    (∀ g ∈ G, (∀ t ∈ T, g * t = t * g) → g = 1) ∧ Nonempty (T ≃* S)

def AlmostSimpleCase (M : ∀ X : Type, Subgroup (Perm X) → Prop) : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Perm X)) (S : Type) [Group S],
    MulAction.IsPreprimitive G X → AlmostSimpleWith G S →
      SubsetCase G ∨ M X G ∨ Nat.card G ≤ bound (Nat.card X)

def AutBound : Prop :=
  ∀ (S : Type) [Group S] [Finite S], (IsSimpleGroup S ∧ ∃ a b : S, a * b ≠ b * a) →
    Nat.card (MulAut S) ≤ Nat.card S ^ 2

theorem nonabelian (S : Type*) [Group S] [IsSimpleGroup S] [Group.IsPerfect S] :
    ∃ a b : S, a * b ≠ b * a := by
  by_contra! h
  exact top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans
    ((commutator_eq_bot_iff S).mpr (isMulCommutative_iff.mpr h)))

theorem self {X : Type} (G : Subgroup (Perm X)) [IsSimpleGroup G] [Group.IsPerfect G] :
    AlmostSimpleWith G G := by
  obtain ⟨a,b,hn⟩ := nonabelian G
  refine ⟨G,le_rfl,fun _ hg _ ht => G.mul_mem (G.mul_mem hg ht) (G.inv_mem hg),
    inferInstance,⟨a,b,hn⟩,?_,⟨MulEquiv.refl _⟩⟩
  intro g hg hc
  have hmem : (⟨g,hg⟩ : G) ∈ Subgroup.center G :=
    Subgroup.mem_center_iff.mpr fun t => Subtype.ext (hc _ t.property).symm
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h|h
  · rw [h,Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · exact (hn (Subgroup.mem_center_iff.mp (show b ∈ Subgroup.center G from
      h.symm ▸ Subgroup.mem_top b) a)).elim

theorem bound_le {d n : ℕ} (hn : 0 < n) (hd : n ≤ d) :
    bound n ≤ (Scales.mk d).P := by
  let r := (Scales.mk d).r
  have h : n < 2^r := lt_of_lt_of_le (show n < d+2 by omega) (Nat.le_pow_clog (by decide) _)
  have hr := Nat.log_lt_of_lt_pow hn.ne' h
  calc
    _ ≤ n * ∏ _ ∈ Finset.range (Nat.log 2 n), n :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod fun _ _ => Nat.sub_le _ _)
    _ = n ^ (Nat.log 2 n + 1) := by rw [Finset.prod_const,Finset.card_range,pow_succ']
    _ ≤ (2^r)^r := (Nat.pow_le_pow_left h.le _).trans
      (Nat.pow_le_pow_right (by positivity) hr)
    _ = _ := by rw [← pow_mul,← pow_two]; rfl

theorem small_degree {d n : ℕ} (hn : n ≤ 24) (hd : n ≤ d) :
    n.factorial ≤ (Scales.mk d).P ^ 4 := by
  let r := (Scales.mk d).r
  have h : n + 2 ≤ 2^r := (Nat.add_le_add_right hd 2).trans (Nat.le_pow_clog (by decide) _)
  change _ ≤ (2 ^ (r^2)) ^ 4
  by_cases hr : 5 ≤ r
  · exact (Nat.factorial_le hn).trans (le_trans (show Nat.factorial 24 ≤ (2 ^ (5^2))^4 by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hr 2)) _))
  have hp : 1 ≤ r := (Scales.mk d).r_pos
  interval_cases r
  · exact (Nat.factorial_le (show n ≤ 0 by norm_num at h; omega)).trans (by decide)
  · exact (Nat.factorial_le (show n ≤ 2 by norm_num at h; omega)).trans (by decide)
  · exact (Nat.factorial_le (show n ≤ 6 by norm_num at h; omega)).trans (by decide)
  · exact (Nat.factorial_le (show n ≤ 14 by norm_num at h; omega)).trans (by decide)

variable {M : ∀ X : Type, Subgroup (Perm X) → Prop}

theorem AlmostSimpleCase.order (main : AlmostSimpleCase M)
    (small : ∀ (X : Type) [Finite X] (G : Subgroup (Perm X)), M X G → Nat.card X ≤ 24)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d : ℕ} (hd : EmbedsSym d T) (halt : ¬ NaturalAlternating T) :
    Nat.card T ≤ (Scales.mk d).P ^ 4 := by
  obtain ⟨X,_,G,hx,hg,⟨e⟩⟩ := hd.primitive
  have : IsSimpleGroup G := e.symm.isSimpleGroup
  have : Group.IsPerfect G := Group.IsPerfect.ofSurjective
    (f := e.toMonoidHom) e.surjective
  rw [Nat.card_congr e.toEquiv]
  rcases main X G G hg (self G) with h|h|h
  · obtain ⟨n,hn,⟨f⟩⟩ := h.alternating
    have ht : n ≤ 6 := by
      by_contra! ht
      exact halt ⟨n,ht,⟨e.trans f⟩⟩
    have hcard : Nat.card G ≤ n.factorial := by
      rw [Nat.card_congr f.toEquiv]
      simpa only [Nat.card_perm,Nat.card_fin] using Subgroup.card_le_card_group (alternatingGroup (Fin n))
    rw [← Nat.card_congr e.toEquiv] at hcard ⊢
    exact (le_min hcard hd.card).trans (by
      rw [← Nat.monotone_factorial.map_min]
      exact small_degree ((min_le_left n d).trans (by omega)) (min_le_right n d))
  · have hcard := Subgroup.card_le_card_group G
    rw [Nat.card_perm] at hcard
    exact hcard.trans (small_degree (small X G h) hx)
  · have hnt : Nonempty X := by
      by_contra! he
      have : Subsingleton G := inferInstance
      exact not_subsingleton G this
    exact h.trans ((bound_le Nat.card_pos hx).trans (Nat.le_self_pow (by decide) _))

theorem AlmostSimpleCase.aut (main : AlmostSimpleCase M)
    (small : ∀ (X : Type) [Finite X] (G : Subgroup (Perm X)), M X G → Nat.card X ≤ 24)
    (aut : AutBound) {d : ℕ} : ExceptionalAut.{0} d 8 := by
  intro T _ _ _ _ hd ha _
  exact (aut T ⟨inferInstance,nonabelian T⟩).trans
    ((Nat.pow_le_pow_left (main.order small hd ha) 2).trans (pow_mul _ 4 2).ge)

end GI.Simple.Maroti



