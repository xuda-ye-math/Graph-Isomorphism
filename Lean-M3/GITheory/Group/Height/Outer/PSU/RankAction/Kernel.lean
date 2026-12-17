import GITheory.Group.Height.Outer.PSU.RankAction.Derived

/-!
# The kernel of the unitary root action

One root already detects the full coefficient action in the ordered
pair stabilizer. Its pointwise stabilizer fixes the entire rank-one
image. In particular the exchange and the split torus are fixed even
without assuming membership in a derived subgroup.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Hermitian
open scoped MatrixGroups

namespace RankAction

variable {k T : Type*} [Field k] [Finite k] [Group T]

private theorem second_faithful (e : RankTwo.pair k)
    (he : ∀ x, RankTwo.second e x = x) : e = 1 := by
  have h₁ : RankTwo.first e 1 = 1 := by
    apply mul_left_cancel₀ (RankTwo.first_one_ne e)
    calc
      _ = RankTwo.first e 1 ^ 2 * RankTwo.second e 1 := by rw [he,mul_one,pow_two]
      _ = _ := by rw [← RankTwo.first_second,mul_one]
  apply RankTwo.first_ext
  intro x
  rw [RankTwo.first_second,h₁,he,one_pow,one_mul]
  exact RankTwo.upper_injective (RankTwo.on_upper 1 x)

theorem kernel_iff (p : SL(2,k) →* T) (hp : p.ker ≤ Subgroup.center SL(2,k))
    (a : MulAut T) (e : RankTwo.pair k)
    (he : ∀ x : k, a (p (upper x)) = p (upper (RankTwo.first e x)) ∧
      a (p (lower x)) = p (lower (RankTwo.second e x))) :
    (e = 1 ↔ ∀ x : k, a (p (lower x)) = p (lower x)) ∧
    (e = 1 ↔ ∀ u ∈ p.range, a u = u) := by
  have hf (h : e = 1) : ∀ u ∈ p.range, a u = u := by
    subst e
    rintro _ ⟨g,rfl⟩
    apply root_induction (fun b => a (p b) = p b) _ _ _ g
    · intro x
      rw [(he x).1,← RankTwo.upper_injective (RankTwo.on_upper 1 x)]
    · intro x
      rw [(he x).2,← RankTwo.lower_injective (RankTwo.on_lower 1 x)]
    intro b c hb hc
    rw [map_mul,map_mul,hb,hc]
  have hi (h : ∀ x : k, a (p (lower x)) = p (lower x)) : e = 1 := by
    apply second_faithful
    intro x
    apply RankTwo.lower_injective
    change LinearRoot.proj (Fin 2) k (lower (RankTwo.second e x)) =
      LinearRoot.proj (Fin 2) k (lower x)
    apply (projective p hp).injective
    rw [projective_apply,projective_apply]
    apply congrArg
    exact Subtype.ext ((he x).2.symm.trans (h x))
  exact ⟨⟨fun h x => hf h _ ⟨_,rfl⟩,hi⟩,⟨hf,fun h => hi (fun x => h _ ⟨_,rfl⟩)⟩⟩

end RankAction

variable {F ι T : Type*} [Field F] [StarRing F] [Finite F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)

include hk in
theorem pair_coefficient_kernel :
    ∃ f : pair q δ hd hs →* RankTwo.pair (fixed F), ∀ a,
      (a ∈ f.ker ↔ ∀ u ∈ root q, a.val u = u) ∧
      (a ∈ f.ker ↔ ∀ u ∈ (RankAction.image q δ hd hs).range, a.val u = u) := by
  let p := RankAction.image q δ hd hs
  have hp := RankAction.central_kernel q δ hd hs hk
  have stable (a : pair q δ hd hs) (R : Subgroup T) (ha : R.map a.val.toMonoidHom = R)
      (r : fixed F → SL(2,fixed F)) (hr : ∀ u, u ∈ R ↔ ∃ x, p (r x) = u)
      (x : fixed F) : ∃ y, a.val (p (r x)) = p (r y) := by
    have h : a.val (p (r x)) ∈ R.map a.val.toMonoidHom := ⟨_,(hr _).mpr ⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := (hr _).mp (ha ▸ h)
    exact ⟨y,hy.symm⟩
  obtain ⟨f,hf⟩ := RankAction.coefficient_action p hp (pair q δ hd hs)
    (fun a => stable a _ a.property.2 _ (RankAction.opposite_iff q δ hd hs))
    (fun a => stable a _ a.property.1 _ (RankAction.root_iff q δ hd hs))
  refine ⟨f,fun a => ?_⟩
  obtain ⟨hl,hr⟩ := RankAction.kernel_iff p hp a.val (f a) (hf a)
  refine ⟨⟨?_,?_⟩,hr⟩
  · intro ha u hu
    obtain ⟨x,rfl⟩ := (RankAction.root_iff q δ hd hs _).mp hu
    exact hl.mp ha x
  intro ha
  exact hl.mpr fun x => ha _ ((RankAction.root_iff q δ hd hs _).mpr ⟨x,rfl⟩)

include hk in
theorem pair_fixes_of_root (a : pair q δ hd hs) (ha : ∀ u ∈ root q, a.val u = u) :
    a.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) ∧
    (∀ t ht hts, a.val (q (torus ι t ht hts)) = q (torus ι t ht hts)) := by
  obtain ⟨f,hf⟩ := pair_coefficient_kernel q hk δ hd hs
  have h := (hf a).2.mp ((hf a).1.mpr ha)
  exact ⟨h _ (RankAction.weyl_mem q δ hd hs),
    fun t ht hts => h _ (RankAction.torus_mem q δ hd hs t ht hts)⟩

end GI.Height.OuterBudget.Unitary
