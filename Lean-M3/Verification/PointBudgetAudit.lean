import GITheory.Group.Splitting.Test

/-!
# Independent checks of the cubic point budget

We expose a single numerical constant, the ordinary forward convention
for a permutation group and the actual missing coset at any simple
layer of a group with a possibly nonfaithful permutation projection.
No solvability assumption on outer automorphism groups is used.
-/

namespace GI.Verification.PointBudgetAudit

open Equiv

theorem cubic (n : ℕ) :
    Splitting.budget n ≤ 2^198 * (1 + Nat.log 2 n)^3 := by
  have hp : 1 ≤ (1 + Nat.log 2 n)^3 := Nat.one_le_pow _ _ (by omega)
  have hc : 12 * (2^194 + 4096 : ℕ) + 1 ≤ 2^198 := by decide
  unfold Splitting.budget Splitting.coefficient Primitive.height
  rw [Nat.add_comm (Nat.log 2 n)]
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left hp _

variable {X G T : Type*} [Finite X] [Group G] [Group T] [IsSimpleGroup T]

theorem projected (π : G →* Perm X) (q : G →* T) (hna : ¬ IsMulCommutative T)
    (hq : Function.Surjective q)
    (hinvisible : ∀ g, (∀ x, π g x = x) → q g = 1) :
    ∃ s : Finset X, s.Nonempty ∧ s.card ≤ 2^198 * (1 + Nat.log 2 (Nat.card X))^3 ∧
      ∃ t : T, ∀ g : G, (∀ x ∈ s, π g x = x) → q g ≠ t := by
  have := Simple.perfect_of_nonabelian hna
  let ρ := RightAction.ofPerm π
  have hk : ρ.toPerm.ker ≤ q.ker := by
    rw [RightAction.toPerm_ofPerm]
    intro g hg
    exact MonoidHom.mem_ker.mpr (hinvisible g (by rw [MonoidHom.mem_ker.mp hg]; intro; rfl))
  obtain ⟨s,hs,hc,t,ht⟩ := Splitting.point_test ρ q hq hk
  refine ⟨s,hs,hc.trans (cubic _),t,fun g hg => ht g ?_⟩
  intro x hx
  exact Perm.inv_eq_iff_eq.mpr (hg x hx).symm

theorem ordinary (H : Subgroup (Perm X)) (q : H →* T)
    (hna : ¬ IsMulCommutative T) (hq : Function.Surjective q) :
    ∃ s : Finset X, s.Nonempty ∧ s.card ≤ 2^198 * (1 + Nat.log 2 (Nat.card X))^3 ∧
      (fixingSubgroup H (s : Set X)).map q < ⊤ := by
  have hk (g : H) (hg : ∀ x, H.subtype g x = x) : q g = 1 := by
    have he : g = 1 := Subtype.ext (Perm.ext hg)
    rw [he,map_one]
  obtain ⟨s,hs,hc,t,ht⟩ := projected H.subtype q hna hq hk
  refine ⟨s,hs,hc,lt_top_iff_ne_top.mpr ?_⟩
  intro he
  obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp (show t ∈ (fixingSubgroup H (s : Set X)).map q
    from he.symm ▸ Subgroup.mem_top _)
  exact ht g ((mem_fixingSubgroup_iff H).mp hg) rfl

theorem layer (π : G →* Perm X) (B : Subgroup G) (N : Subgroup B) [N.Normal]
    [IsSimpleGroup (B ⧸ N)] (hna : ¬ IsMulCommutative (B ⧸ N))
    (hk : B ⊓ π.ker ≤ N.map B.subtype) :
    ∃ s : Finset X, s.Nonempty ∧ s.card ≤ 2^198 * (1 + Nat.log 2 (Nat.card X))^3 ∧
      ∃ b : B, ∀ g : B, (∀ x ∈ s, π g.val x = x) → g⁻¹ * b ∉ N := by
  have hkill (g : B) (hg : ∀ x, (π.comp B.subtype) g x = x) :
      QuotientGroup.mk' N g = 1 := by
    have he : π g.val = 1 := Perm.ext hg
    obtain ⟨a,ha,ha'⟩ := hk (show g.val ∈ B ⊓ π.ker from
      ⟨g.property,MonoidHom.mem_ker.mpr he⟩)
    exact (QuotientGroup.eq_one_iff g).mpr (B.subtype_injective ha' ▸ ha)
  obtain ⟨s,hs,hc,t,ht⟩ := projected (π.comp B.subtype) (QuotientGroup.mk' N) hna
    (QuotientGroup.mk'_surjective N) hkill
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N t
  exact ⟨s,hs,hc,b,fun g hg hin => ht g hg (QuotientGroup.eq.mpr hin)⟩

end GI.Verification.PointBudgetAudit

#print axioms GI.Splitting.point_test
#print axioms GI.Verification.PointBudgetAudit.cubic
#print axioms GI.Verification.PointBudgetAudit.projected
#print axioms GI.Verification.PointBudgetAudit.ordinary
#print axioms GI.Verification.PointBudgetAudit.layer
