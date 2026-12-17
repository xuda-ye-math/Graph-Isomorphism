import GIReduce.Auxiliary.Normalization.Orbit
import GIReduce.Auxiliary.Normalization.Number

/-!
# Turning a computed maximal block system into a branch

The quotient is used only as the set of rows. All new letters
still belong to the original alphabet.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X} {s : ℕ}

namespace Path

variable (x : Path π s) (D : Data π) (u : Focus x.frame)

def partition {r : Setoid ↥u.cell.points} [DecidableRel r.r]
    (ht : (RightAction.ofPerm u.action).Transitive)
    (hm : (RightAction.ofPerm u.action).MaximalPartition r)
    (hp : ¬ (RightAction.ofPerm u.action).Primitive) : Witness x.frame := by
  let q := Quotient.mk r
  let ρ := RightAction.ofPerm u.action
  let σ := ρ.onBlocks r hm.invariant
  let l := u.cell.letters D.letters
  let a := q (x.start D u)
  have he : ∀ y, Nat.card (Number.Fiber q y) = Nat.card (Number.Fiber q a) :=
    fun y => ht.equal_blocks hm.invariant y a
  have hn : ¬ Function.Injective q := by
    intro hq
    have hb : r = ⊥ := bot_unique fun _ _ h => hq (Quotient.sound h)
    apply hp
    refine ⟨ht,?_,?_⟩
    · have := hm.nontrivial
      obtain ⟨b,c,hbc⟩ := exists_pair_ne (Quotient r)
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
      obtain ⟨z,rfl⟩ := Quotient.mk_surjective c
      exact ⟨y,z,fun h => hbc (congrArg q h)⟩
    · intro t hit
      by_cases h : t = ⊤
      · exact Or.inr h
      · exact Or.inl (bot_unique ((hm.maximal t hit h (hb.symm ▸ bot_le)).trans hb.le))
  let rows := (l.map q).dedup
  have hy (y : Quotient r) : y ∈ rows := by
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective y
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨z,u.cell.lists _ _,rfl⟩)
  let : Fintype (Quotient r) := Fintype.ofList rows hy
  let A : Grid u (Quotient r) := {
    cols := Number.columns q l a
    read := Number.read q l (u.cell.lists _) a he
    blocks := σ.toPerm
    project := by
      intro g z
      rw [Number.read_row,Number.read_row,RightAction.toPerm_apply]
      change q (u.action g z) = (ρ.onBlocks r hm.invariant).act (q z) g⁻¹
      rw [show (ρ.onBlocks r hm.invariant).act (q z) g⁻¹ = q (ρ.act z g⁻¹)
        from RightAction.onBlocks_mk hm.invariant z _]
      simp [ρ]
    rows_ge := by rw [← Nat.card_eq_fintype_card]; exact hm.card.1
    cols_ge := Number.wide q l (u.cell.lists _) a he hn }
  have hlen : rows.length = Fintype.card (Quotient r) := by
    rw [← List.toFinset_card_of_nodup (show rows.Nodup from List.nodup_dedup _)]
    rw [Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hy i)),Finset.card_univ]
  exact A.branch rows hlen hy

def imprimitive (h : threshold s ≤ u.cell.size)
    (ht : (RightAction.ofPerm u.action).Transitive)
    (hp : ¬ (RightAction.ofPerm u.action).Primitive) : Witness x.frame :=
  let : Nontrivial ↥u.cell.points := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by decide : 1 < 8) ((eight s).trans h))
  x.partition D u ht (Blocks.search_maximal (RightAction.ofPerm u.action)
    (u.cell.letters D.letters) x.localList (u.cell.lists _) x.local_top) hp

end Path

end GI.Auxiliary.Normalization
