import GIReduce.LogSquared.Classical.Scan
import GITheory.LogSquared.Classical.Volume

/-!
# A polynomial request bound for selecting the short vector

The final search is charged even when there is no nonzero entry.
In the nontrivial representation case the first dimension estimate
bounds every row enumeration and the number of passes.
-/

namespace GI.LogSquared.Classical.Natural.Sums
open Matrix Module
open scoped MatrixGroups

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (ρ : G →* (V ≃ₗ[K] V))

def pick : List V → Plan G V (Option V)
  | [] => .done none
  | x::s => (test x).bind fun z => if z then pick s else .done (some x)

theorem pick_spec (s : List V) :
    Counted (service ρ) (pick s) (s.find? fun x => decide (x ≠ 0)) s.length := by
  induction s with
  | nil => exact Counted.ret _ _ _
  | cons x s ih =>
    have h : Counted (service ρ) (test x) (decide (x = 0)) 1 := ⟨rfl,le_rfl⟩
    rw [pick,List.length_cons,Nat.add_comm]
    refine h.bind ?_
    by_cases hx : x = 0
    · simpa [hx] using ih
    · simpa [hx] using Counted.ret (service ρ) (some x) s.length

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {n : ℕ} (l : Dual (ZMod p) F)
    (rows : ∀ j, Enumeration (Ix j → F)) (prime : Enumeration (ZMod p))
    (e : Unit ⊕ Ix n ≃ Fin (n+2))

def select (s : List V) : Plan SL(n+2,F) V (Option V) :=
  (walk l rows prime n (SpecialLinearGroup.reindex F e).toMonoidHom s).bind pick

theorem budget {q p h : ℕ} (hq : 2 ≤ q) (hp : p ≤ q) (hn : q^(n+2) ≤ h^3) :
    bill q p n ≤ 6*h^6 := by
  have hv : q^(n+1) ≤ h^3 := (Nat.pow_le_pow_right (by omega) (by omega)).trans hn
  have hr : n ≤ h^3 := (show n < 2^n from Nat.lt_two_pow_self).le.trans
    ((Nat.pow_le_pow_left hq _).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hv))
  apply (bill_le (by omega) hp n).trans
  exact (Nat.mul_le_mul hr (Nat.mul_le_mul_left 6 hv)).trans_eq (by ring)

variable [FiniteDimensional K V]

theorem select_spec (hn : 1 ≤ n) (hp : (p : K) ≠ 0)
    (r : SL(n+2,F) →* (V ≃ₗ[K] V)) (hr : r ≠ 1) (s : List V) :
    Counted (service r) (select l rows prime e s) (vector l e r s)
      (s.length*(6*(finrank K V)^6+1)) := by
  let E := SpecialLinearGroup.reindex F e
  have he : r.comp E.toMonoidHom ≠ 1 := by
    intro h
    apply hr
    ext1 a
    obtain ⟨b,rfl⟩ := E.surjective a
    exact DFunLike.congr_fun h b
  have hvol := block_volume (by rw [ix_card]; omega) hp _ he
  rw [ix_card,Nat.card_eq_fintype_card] at hvol
  have hpq := Nat.card_le_card_of_injective _ (algebraMap (ZMod p) F).injective
  rw [Nat.card_zmod,Nat.card_eq_fintype_card] at hpq
  have hle := budget (n := n) Fintype.one_lt_card hpq hvol
  rw [Nat.mul_add _ _ 1,Nat.mul_one]
  refine ((walk_spec r l rows prime n E.toMonoidHom s).relax (Nat.mul_le_mul_left _ hle)).bind ?_
  have h := pick_spec r (scan l n (Pair.ofFull (r.comp E.toMonoidHom)) s)
  rw [scan_length] at h
  exact h

end GI.LogSquared.Classical.Natural.Sums

