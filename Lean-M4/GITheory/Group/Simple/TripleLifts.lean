import GITheory.Group.Simple.NestedLift
import GITheory.Group.Simple.WideLines
import GITheory.Group.Simple.OrbitCount

/-!
# Triple stabilizer lifts under triple transitivity

The one-mark improvement permits a second line argument after
fixing any anchor. Consequently every three-point lift moves all
remaining letters when the action is triply transitive and the
degree is at least sixteen.
-/

namespace GI.RightAction.ShortTest.Obstruction

universe u w

variable {G X : Type u} {T : Type w} [Group G] [Group T] [Finite G]
    [Fintype X] [DecidableEq X] [IsSimpleGroup T] [Group.IsPerfect T]
    {ρ : RightAction G X} {p : G →* T} (h : Obstruction ρ p) {a b c : X}
    (hd : (ρ.puncture {a}).Double) (hn : 16 ≤ Nat.card X)

include h hd hn

theorem puncture_line {x y : Off {a}} (hxy : x ≠ y) :
    (ρ.puncture {a}).line (p.comp (ρ.atPoints {a}).subtype) x y = {x,y} := by
  let k := Nat.log 2 (Nat.card X)
  have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hcover := h.covers.puncture (s := {a}) (m := k-1+1)
    (by rw [Finset.card_singleton]; unfold k at *; omega)
  apply hcover.wide_line hd (puncture_faithful h.faithful _) (by omega) hxy
  rw [← Nat.card_eq_fintype_card,off_card,Finset.card_singleton,Nat.sub_add_cancel (by omega),
    show k-1+2 = k+1 by omega]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem triple_fixed (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ρ.selected p {a,b,c} = {a,b,c} := by
  let s : Finset X := {a}
  let y : Off s := ⟨b,fun he => hab (Finset.mem_singleton.mp he).symm⟩
  let z : Off s := ⟨c,fun he => hac (Finset.mem_singleton.mp he).symm⟩
  have hyz : y ≠ z := fun he => hbc (congrArg Subtype.val he)
  let t : Finset (Off s) := {y,z}
  have hk := h.degree.1
  have ht : s.card + t.card ≤ Nat.log 2 (Nat.card X)+1 := by
    rw [show s.card = 1 from rfl,show t.card = 2 from Finset.card_pair hyz]
    omega
  have he : s ∪ t.image Subtype.val = {a,b,c} := by simp [s,t,y,z,Finset.insert_comm]
  apply Finset.Subset.antisymm _ (h.covers.self_selected
    (show ({a,b,c} : Finset X).card ≤ Nat.log 2 (Nat.card X)+1 by
      rw [← he]
      exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add_left Finset.card_image_le _).trans ht)))
  intro x hx
  by_cases hxa : x = a
  · simp [hxa]
  let w : Off s := ⟨x,fun h' => hxa (Finset.mem_singleton.mp h')⟩
  have hw : w ∈ (ρ.puncture {a}).line (p.comp (ρ.atPoints {a}).subtype) y z := by
    apply ((ρ.puncture s).mem_selected _).mpr
    apply (h.covers.puncture_fixed ht w).mpr
    rw [he]
    exact (ρ.mem_selected p).mp hx
  rw [h.puncture_line hd hn hyz] at hw
  rw [← he]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val (show w ∈ t from hw))

theorem triple_lift_count (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : Finset X)
    (hm : ∀ x ∈ u, x ≠ a ∧ x ≠ b ∧ x ≠ c)
    (hsep : ∀ x ∈ u, ∀ y ∈ u, ∀ g ∈ ρ.pointLift p {a,b,c}, ρ.act x g = y → x = y) :
    u.card ≤ 7 := by
  have hcard : ({a,b,c} : Finset X).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
  have hk := h.degree.1
  have hmove (x) (hx : x ∈ u) : x ∉ ρ.selected p {a,b,c} := by
    rw [h.triple_fixed hd hn hab hac hbc]
    simp [(hm x hx).1,(hm x hx).2.1,(hm x hx).2.2]
  have := h.orbit_count (s := {a,b,c}) (by omega) (by omega) u hmove hsep
  rw [hcard] at this
  omega

end GI.RightAction.ShortTest.Obstruction
