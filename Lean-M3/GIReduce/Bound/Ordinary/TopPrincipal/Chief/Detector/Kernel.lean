import GIReduce.Bound.Ordinary.Elementary.Detector
import GITheory.Group.Simple.NormalImages

/-!
# A detector sees normal subgroups through every nonzero quotient

A normal subgroup of the product having nontrivial projection to a
simple coordinate contains every element supported there. If all its
differences lie in a proper subspace of the detector, the activity
condition at that coordinate gives a contradiction.
-/

namespace GI.Vector.Source.Detector

open GI.FiniteAlgebra GI.Vector.Affine

variable {I : Type} {T : I → Type} [∀ i, Group (T i)]

private theorem supported_mem [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    {D : Subgroup (∀ i, T i)} [hn : D.Normal] {g : ∀ i, T i} (hg : g ∈ D)
    {i : I} (hi : g i ≠ 1) (x : ∀ i, T i) (hx : ∀ j, j ≠ i → x j = 1) : x ∈ D := by
  classical
  let p := Pi.evalMonoidHom T i
  let q : (∀ j, T j) →* ∀ j : {j // j ≠ i}, T j.val :=
    MonoidHom.pi fun j => Pi.evalMonoidHom T j.val
  have hsingle (t : T i) : ∃ y ∈ q.ker, p y = t := by
    refine ⟨Function.update (1 : ∀ j, T j) i t,MonoidHom.mem_ker.mpr ?_,
      Function.update_self i t (1 : ∀ j, T j)⟩
    exact funext fun j => Function.update_of_ne j.property _ _
  have hp : Function.Surjective p := by
    intro t
    obtain ⟨y,_,he⟩ := hsingle t
    exact ⟨y,he⟩
  have hd : D.map p = ⊤ := by
    apply (hn.map p hp).eq_bot_or_eq_top.resolve_left
    intro h
    exact hi ((Subgroup.map_eq_bot_iff _).mp h hg)
  have hk : q.ker.map p = ⊤ := top_unique fun t _ => hsingle t
  have hu := Simple.map_inf p D q.ker hd hk
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (show x i ∈ (D ⊓ q.ker).map p from
    hu.symm ▸ Subgroup.mem_top _)
  have hyx : y = x := by
    funext j
    by_cases hj : j = i
    · subst j
      exact he
    exact (congrFun (MonoidHom.mem_ker.mp hy.2) ⟨j,hj⟩).trans (hx j hj).symm
  exact hyx ▸ hy.1

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {f : G →* ∀ i, T i} (D : Detector ρ f)

theorem act_eq {g h : G} (he : f g = f h) (v : U) (hv : v ∈ D.A) :
    ρ.act g v = ρ.act h v := by
  have hk : g * h⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  calc
    _ = ρ.act (g * h⁻¹ * h) v := by rw [inv_mul_cancel_right]
    _ = _ := by rw [ρ.act_mul,D.kernel _ hk v hv]

theorem normal_kernel [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (hf : Function.Surjective f) (L : Subgroup G) [hn : L.Normal]
    (B : Submodule F U) (hB : ¬ D.A ≤ B)
    (hkill : ∀ g ∈ L, ∀ v ∈ D.A, ρ.act g v - v ∈ B) :
    L ≤ f.ker := by
  have := hn.map f hf
  intro g hg
  apply MonoidHom.mem_ker.mpr
  funext i
  by_contra hi
  apply hB
  apply D.active i B
  intro h hh v hv
  have hm : f g ∈ L.map f := Subgroup.mem_map.mpr ⟨g,hg,rfl⟩
  obtain ⟨k,hk,he⟩ := Subgroup.mem_map.mp (supported_mem hm hi (f h) hh)
  rw [← D.act_eq he v hv]
  exact hkill k hk v hv

theorem maximal_below [Finite U] :
    ∃ B : Submodule F U, B < D.A ∧ StableOn ρ ⊤ B ∧
      ∀ W : Submodule F U, W ≤ D.A → StableOn ρ ⊤ W → ¬ W ≤ B → W ⊔ B = D.A := by
  have := subspacesFinite F U
  let s := {B : Submodule F U | B < D.A ∧ StableOn ρ ⊤ B}
  have hbot : StableOn ρ ⊤ ⊥ := by
    intro g _ v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨B,⟨hb,hs⟩,hm⟩ := (Set.toFinite s).exists_maximal
    ⟨⊥,bot_lt_iff_ne_bot.mpr D.nonzero,hbot⟩
  refine ⟨B,hb,hs,?_⟩
  intro W hw hs' hn
  exact (sup_le hw hb.le).eq_or_lt.resolve_right fun hlt =>
    hn (le_sup_left.trans (hm ⟨hlt,hs'.sup hs⟩ le_sup_right))

theorem block_kernel [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (hf : Function.Surjective f) (L : Subgroup G) [L.Normal]
    {W B : Submodule F U} (hb : B < D.A) (hs : StableOn ρ ⊤ B) (hw : W ⊔ B = D.A)
    (hkill : ∀ g ∈ L, ∀ v ∈ W, ρ.act g v - v ∈ B) :
    L ≤ f.ker := by
  apply D.normal_kernel hf L B hb.not_ge
  intro g hg v hv
  rw [← hw] at hv
  obtain ⟨w,hw,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,add_sub_add_comm]
  exact B.add_mem (hkill g hg w hw) (B.sub_mem (hs g (Subgroup.mem_top _) b hb) hb)

end GI.Vector.Source.Detector
