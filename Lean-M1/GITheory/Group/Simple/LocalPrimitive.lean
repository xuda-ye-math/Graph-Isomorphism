import GITheory.Group.Simple.InsertTest
import GITheory.Group.Simple.HalfBlocks

/-!
# Local primitivity in a minimum counterexample

A transitive restriction at a marked set must be primitive if both
sides of every nontrivial block decomposition fit the test budget.
In particular the stabilizer of one letter in a doubly transitive
counterexample acts primitively on the other letters.
-/

namespace GI.RightAction

universe u w

variable {G X Y : Type u} {T : Type w} [Group G] [Group T]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    (hmin : ShortTest.Smaller.{u,w} T (Nat.card X)) (hnt : ¬ ρ.ShortTest p)

include hmin hnt

theorem local_primitive [Finite Y] {s : Finset X} (hs : 0 < s.card)
    (σ : RightAction (ρ.atPoints s) Y) (ht : σ.Transitive)
    (ho : Function.Surjective (p.comp (ρ.atPoints s).subtype))
    (hk : σ.toPerm.ker ≤ (p.comp (ρ.atPoints s).subtype).ker)
    (i : Y → X) (hi : ∀ g : ρ.atPoints s, ∀ y, ρ.act (i y) g.val = i y → σ.act y g = y)
    (hn : Nat.card Y < 2 * 2 ^ (Nat.log 2 (Nat.card X) + 1 - s.card)) : σ.Primitive := by
  rcases primitive_or_partition _ ho hk with h | ⟨r,hr,hb,hu⟩
  · exact h
  exfalso
  let q := p.comp (ρ.atPoints s).subtype
  have hbp (j : Quotient r) : 0 < Nat.card (Block j) := by
    have : Nonempty (Block j) := ⟨⟨j.out,Quotient.out_eq j⟩⟩
    exact Nat.card_pos
  rcases ((inferInstance : hr.kernel.Normal).map _ ho).eq_bot_or_eq_top with hkill | hfull
  · have hq : 0 < Nat.card (Quotient r) := by
      have := blocks_smaller hb
      have : Nonempty Y := (Nat.card_pos_iff.mp (show 0 < Nat.card Y by omega)).1
      have : Nonempty (Quotient r) := Nonempty.map (Quotient.mk r) inferInstance
      exact Nat.card_pos
    obtain ⟨j⟩ := (Nat.card_pos_iff.mp hq).1
    have := (ht.half_blocks hr hb hu j).1
    obtain ⟨hlt,hbudget⟩ := ShortTest.small_budget (n := Nat.card X) hs hq (by omega)
    have htest := hmin (σ.onBlocks r hr) q hlt ho ((Subgroup.map_eq_bot_iff _).mp hkill)
    apply hnt
    apply ShortTest.insert_test s _ (i ∘ Quotient.out) hbudget _ htest
    intro g y hy
    have he := onBlocks_mk hr y.out g
    rw [Quotient.out_eq,hi g _ hy,Quotient.out_eq] at he
    exact he
  · obtain ⟨j,hj,hj'⟩ := hr.block_quotient q hk hfull
    have := (ht.half_blocks hr hb hu j).2
    obtain ⟨hlt,hbudget⟩ := ShortTest.small_budget (n := Nat.card X) hs (hbp j) (by omega)
    have htest := hmin (hr.onBlock j) _ hlt hj hj'
    exact hnt (ShortTest.insert_block_test s _ _ (i ∘ Subtype.val) hbudget
      (fun g y he => hr.setwise_of_fix j g y (hi g _ he))
      (fun g y he => Subtype.ext (hi g.val _ he)) htest)

end GI.RightAction
