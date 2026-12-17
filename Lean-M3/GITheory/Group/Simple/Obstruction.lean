import GITheory.Group.Simple.DoubleReduction
import GITheory.Group.Simple.MovingOrbit
import GITheory.Group.Simple.LocalPrimitive
import GITheory.Group.Simple.Puncture

/-!
# Structure of a minimum counterexample to logarithmic point tests

It suffices to exclude a faithful doubly transitive counterexample
with all smaller degrees already settled. Such an action remains
primitive after deleting one letter, cannot have degree a power of
two and has large orbits at each ordered pair.
-/

namespace GI.RightAction.ShortTest

open GI.Primitive

universe u w

variable {G X : Type u} {T : Type w} [Group G] [Group T]

structure Obstruction (ρ : RightAction G X) (p : G →* T) : Prop where
  primitive : ρ.Primitive
  faithful : Function.Injective ρ.toPerm
  double : ρ.Double
  onto : Function.Surjective p
  smaller : Smaller.{u,w} T (Nat.card X)
  failure : ¬ ρ.ShortTest p

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem reduce_to_obstruction (exclude : ∀ {A Y : Type u} [Group A] [Finite A] [Fintype Y]
    (σ : RightAction A Y) (q : A →* T), Obstruction σ q → False) :
    DoubleCase.{u,w} T := by
  apply minimal_to_double
  intro Y _ H h hd q hq hmin
  by_contra hnt
  apply exclude (action H) q
  refine ⟨h,?_,?_,hq,hmin,hnt⟩
  · rw [action,toPerm_ofPerm]
    exact H.subtype_injective
  · intro a b x y hab hxy
    obtain ⟨g,hx,hy⟩ := hd hab hxy
    refine ⟨g⁻¹,?_,?_⟩
    · change (g.val⁻¹)⁻¹ a = x
      rw [inv_inv,hx]
    · change (g.val⁻¹)⁻¹ b = y
      rw [inv_inv,hy]

namespace Obstruction

variable [Finite G] [Fintype X] {ρ : RightAction G X} {p : G →* T} (h : Obstruction ρ p)

include h

theorem covers : ρ.Covers p (Nat.log 2 (Nat.card X)+1) :=
  (no_short_cover h.faithful h.onto h.failure).1

theorem degree : 3 ≤ Nat.log 2 (Nat.card X) ∧ 9 ≤ Fintype.card X :=
  h.covers.log_degree h.faithful rfl

theorem line [DecidableEq X] {a b : X} (hab : a ≠ b) : ρ.line p a b = {a,b} :=
  no_short_line h.faithful h.onto h.failure h.double hab

theorem onto_at {s : Finset X} (hs : s.card ≤ Nat.log 2 (Nat.card X)+1) :
    Function.Surjective (p.comp (ρ.atPoints s).subtype) := by
  rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,h.covers _ hs]

theorem puncture_primitive (x : X) : (ρ.puncture {x}).Primitive := by
  apply local_primitive h.smaller h.failure (s := {x}) (by simp)
    _ (h.double.puncture x) (h.onto_at (by simp)) _ Subtype.val (fun _ _ he => Subtype.ext he)
  · rw [off_card,Finset.card_singleton,Nat.add_sub_cancel,← pow_succ']
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_pow_succ_log_self (by decide) _)
  · rw [MonoidHom.ker_eq_bot _ (puncture_faithful h.faithful _)]
    exact bot_le

theorem strict_power : 2 ^ Nat.log 2 (Nat.card X) < Nat.card X := by
  have := h.primitive.nontrivial
  obtain ⟨x⟩ := h.primitive.nontrivial.to_nonempty
  let s : Finset X := {x}
  let σ := ρ.puncture s
  have ho := h.onto_at (s := s) (by simp [s])
  have hk : σ.toPerm.ker ≤ (p.comp (ρ.atPoints s).subtype).ker := by
    rw [MonoidHom.ker_eq_bot _ (puncture_faithful h.faithful _)]
    exact bot_le
  have hp : 0 < Nat.card (Off s) := by
    have := (h.puncture_primitive x).nontrivial
    exact Nat.card_pos
  by_contra! he
  have hlt : Nat.card (Off s) < 2^(Nat.log 2 (Nat.card X)+1-s.card) := by
    rw [off_card,show s.card = 1 from rfl,Nat.add_sub_cancel]
    have hpos := Nat.card_pos (α := X)
    omega
  obtain ⟨hlt',hbudget⟩ := small_budget (show 0 < s.card by simp [s]) hp hlt
  have test := h.smaller σ _ hlt' ho hk
  exact h.failure (insert_test s σ Subtype.val hbudget (fun _ _ he' => Subtype.ext he') test)

theorem pair_size [DecidableEq X] {a b : X} (hab : a ≠ b) {Y : Finset X}
    (hy : ∀ x ∈ Y, ∀ g ∈ ρ.pointLift p {a,b}, ρ.act x g ∈ Y)
    (hm : ∃ x ∈ Y, x ≠ a ∧ x ≠ b) :
    2 ^ (Nat.log 2 (Nat.card X) - 1) ≤ Y.card := by
  have hs := Finset.card_pair hab
  have hk := h.degree.1
  have ho := h.covers {a,b} (by omega)
  obtain ⟨x,hx,hxa,hxb⟩ := hm
  have hmove : x ∉ ρ.selected p {a,b} := by
    change x ∉ ρ.line p a b
    rw [h.line hab]
    simp [hxa,hxb]
  have hle := moving_size h.smaller h.failure (by omega) ho hy ⟨x,hx,hmove⟩
  rw [hs,show Nat.log 2 (Nat.card X) + 1 - 2 = Nat.log 2 (Nat.card X) - 1 by omega] at hle
  exact hle

end Obstruction

end GI.RightAction.ShortTest
