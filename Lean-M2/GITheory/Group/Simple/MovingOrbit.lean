import GITheory.Group.Simple.MovingBlock
import GITheory.Group.Simple.SmallTest

/-!
# Moving orbits in a minimum counterexample

Once some letters have been fixed, the canonical lift of their
stabilizer acts on the remaining letters. Each of its nonsingleton
orbits is large. This also bounds every invariant set containing
such an orbit, even if other elements of the stabilizer move the set.
-/

namespace GI.RightAction

open Simple

universe u w

variable {G X : Type u} {T : Type w} [Group G] [Group T] [Finite G] [Fintype X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    (hmin : ShortTest.Smaller.{u,w} T (Nat.card X)) (hnt : ¬ ρ.ShortTest p)

include hmin hnt

theorem moving_size {s : Finset X} (hs : 0 < s.card)
    (ho : (ρ.atPoints s).map p = ⊤)
    {Y : Finset X} (hy : ∀ x ∈ Y, ∀ g ∈ ρ.pointLift p s, ρ.act x g ∈ Y)
    (hm : ∃ x ∈ Y, x ∉ ρ.selected p s) :
    2 ^ (Nat.log 2 (Nat.card X) + 1 - s.card) ≤ Y.card := by
  obtain ⟨x,hx,hmove⟩ := hm
  let A := ρ.atPoints s
  let σ := ρ.comap A.subtype
  let u := p.comp A.subtype
  have hu : Function.Surjective u := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,ho]
  obtain ⟨L⟩ := Position.exists_lift hu
  have he : ρ.pointLift p s = L.J.map A.subtype := coreLift.of_lift L
  let r := σ.orbitPartition L.J
  let i := Quotient.mk r x
  have hr := σ.orbit_invariant L.J
  have hb : L.J ≤ hr.setwise i := by
    intro g hg
    rw [Invariant.setwise,mem_stabilizer,show i = Quotient.mk r x from rfl,onBlocks_mk]
    exact (Quotient.sound (s := r) (show r x (σ.act x g) from ⟨g,hg,rfl⟩)).symm
  have hm : ¬ L.J ≤ σ.stabilizer x := by
    intro hk
    apply hmove
    apply (ρ.mem_selected p).mpr
    change ρ.pointLift p s ≤ ρ.stabilizer x
    rw [he]
    rintro _ ⟨g,hg,rfl⟩
    exact hk hg
  obtain ⟨honto,hker⟩ := L.moving_block hr i hb ⟨⟨x,rfl⟩,hm⟩
  have hsub (y : Block i) : y.val ∈ Y := by
    obtain ⟨g,hg,hgx⟩ := Quotient.exact y.property.symm
    rw [← hgx]
    exact hy x hx g.val (he.symm ▸ Subgroup.mem_map_of_mem A.subtype hg)
  have hcard : Nat.card (Block i) ≤ Y.card := by
    have hi : Function.Injective (fun y : Block i => (⟨y.val,hsub y⟩ : Y)) :=
      fun _ _ heq => Subtype.ext (congrArg (fun t : Y => t.val) heq)
    exact (Nat.card_le_card_of_injective _ hi).trans
      (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])
  have : Nonempty (Block i) := ⟨⟨x,rfl⟩⟩
  by_contra! hsmall
  obtain ⟨hlt,hbudget⟩ := ShortTest.small_budget hs Nat.card_pos (hcard.trans_lt hsmall)
  have test := hmin (hr.onBlock i) _ hlt honto hker
  exact hnt (ShortTest.insert_block_test s _ _ Subtype.val hbudget
    (hr.setwise_of_fix i) (fun _ _ hz => Subtype.ext hz) test)

end GI.RightAction
