import GIReduce.Abelian.Preliminary.Split.Solve
import GIReduce.Abelian.Preliminary.Split.Trace

/-!
# The named equation group of the split controller

Its generator list is independent of all service replies. Both its
normality and its actual rounded binary length follow from the selected
subgroups in the containing images.
-/

namespace GI.Abelian.Preliminary.Split.Batch

open GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} (B : Batch C)
variable [DecidableEq I]
variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    (h : C.Valid q π e)

def denotedCenter (q : H →* G) : Subgroup G :=
  if B.selected then (listGroup B.centers).map q else ⊥

variable {B h} {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [Fintype I]
    (m : Aggregate.Transports π e) (t : Aggregate.Pairs R)

include a

theorem Valid.center_eq (hs : B.selected = true)
    {E : ∀ i, Subgroup (J i)} [∀ i, (E i).Normal]
    (ha : ∀ i, Heavy.Accept (E i)) (hle : ∀ i, E i ≤ R i) :
    B.denotedCenter q = product π e (Direct.centers (fun i => (E i).subgroupOf (R i))) := by
  rw [denotedCenter,ite_eq_left hs,a.centers_eq ha hle,map_comap_eq_self_of_surjective h.onto]

include m t in
theorem Valid.center_structure :
    (B.denotedCenter q).Normal ∧ IsMulCommutative (B.denotedCenter q) ∧
      B.denotedCenter q ≤ π.ker := by
  cases hs : B.selected with
  | false =>
    rw [denotedCenter,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    exact ⟨inferInstance,inferInstance,bot_le⟩
  | true =>
    obtain ⟨E,_,ha,hle⟩ := a.accepted t hs
    let F := fun i => (E i).subgroupOf (R i)
    rw [a.center_eq hs ha hle]
    refine ⟨m.centers ha,?_,product_le _ _ _⟩
    rw [← center_product]
    exact le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
      (centralizer_le (show (product π e F ⊓ centralizer (product π e F : Set G) :
        Subgroup G) ≤ product π e F from inf_le_left)))

include m t in
theorem Valid.run_spec [DecidableEq Q] (r : Request H) : (B.run r).Correct q (B.denotedCenter q) := by
  cases hs : B.selected with
  | false =>
    have hn := fun he => Bool.false_ne_true (hs.symm.trans he)
    rw [run,ite_eq_right hn,denotedCenter,ite_eq_right hn]
    exact convert_spec _ _ _ h.denominator
  | true =>
    obtain ⟨E,_,ha,hle⟩ := a.accepted t hs
    rw [run,ite_eq_left hs,a.center_eq hs ha hle]
    exact a.script_spec r m ha hle

include t in
theorem Valid.center_bound {v : I → ℕ} (p : ∀ i, Admissible (J i) (v i)) :
    Nat.clog 2 (Nat.card (B.denotedCenter q)) ≤ total v := by
  cases hs : B.selected with
  | false =>
    rw [denotedCenter,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    simp
  | true =>
    obtain ⟨E,_,ha,hle⟩ := a.accepted t hs
    rw [a.center_eq hs ha hle]
    apply Nat.clog_le_of_le_pow
    let F := fun i => (E i).subgroupOf (R i)
    let f := packed π e (Direct.centers F)
    apply (Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans
    rw [Nat.card_pi,total,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    intro i _
    rw [Direct.centers,card_map_of_injective (F i).subtype_injective]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Aggregate.bits _ (p i) (hle i)))

end GI.Abelian.Preliminary.Split.Batch
