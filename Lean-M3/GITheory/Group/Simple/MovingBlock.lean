import GITheory.Group.Simple.InsertTest

/-!
# Restriction to any block moved internally by a minimal lift

The normal lift is rigid, so every nontrivial permutation image of
it determines the simple quotient. If the lift preserves a block
and acts nontrivially there, this property extends to the entire
setwise stabilizer of the block.
-/

namespace GI.Position.Lift

open RightAction

variable {G X T : Type*} [Group G] [Group T] [Finite G] [IsSimpleGroup T]
    [Group.IsPerfect T] {p : G →* T} (L : Lift p) {ρ : RightAction G X}
    {r : Setoid X} (hr : ρ.Invariant r) (i : Quotient r)

theorem kernel_of_moving {U : Type*} [Group U] (f : L.J →* U)
    (hm : f.ker ≠ ⊤) : f.ker ≤ L.proj.ker := by
  rcases (f.normal_ker.map _ L.surjective).eq_bot_or_eq_top with hb | ht
  · exact (Subgroup.map_eq_bot_iff _).mp hb
  · exact False.elim (hm (L.rigid _ ht))

theorem moving_block (hb : L.J ≤ hr.setwise i)
    (hm : ∃ x : Block i, ¬ L.J ≤ ρ.stabilizer x.val) :
    Function.Surjective (p.comp (hr.setwise i).subtype) ∧
      (hr.onBlock i).toPerm.ker ≤ (p.comp (hr.setwise i).subtype).ker := by
  let u := p.comp (hr.setwise i).subtype
  let K := L.J.subgroupOf (hr.setwise i)
  let f := (hr.onBlock i).toPerm.comp (Subgroup.inclusion hb)
  have hk : f.ker ≤ L.proj.ker := by
    apply L.kernel_of_moving
    intro he
    obtain ⟨x,hx⟩ := hm
    apply hx
    intro g hg
    let a : L.J := ⟨g,hg⟩
    have ha : a ∈ f.ker := he.symm ▸ Subgroup.mem_top a
    exact congrArg Subtype.val (((hr.onBlock i).ker_iff_fixed _).mp
      (show Subgroup.inclusion hb a ∈ (hr.onBlock i).toPerm.ker from ha) x)
  have ho : K.map u = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨a,rfl⟩ := L.surjective t
    exact ⟨Subgroup.inclusion hb a,a.property,rfl⟩
  refine ⟨?_,Simple.kill_of_inf u _ K ho ?_⟩
  · intro t
    obtain ⟨a,rfl⟩ := L.surjective t
    exact ⟨Subgroup.inclusion hb a,rfl⟩
  · intro g hg
    exact hk (show (⟨g.val,hg.2⟩ : L.J) ∈ f.ker from hg.1)

end GI.Position.Lift
