import GIReduce.LogSquared.Classical.Project

/-!
# A scan using only the original group action

At a smaller rank compose the current embedding with the Levi map.
No request to an action on an unknown subspace ever occurs. The row
enumerations are used only for indices between two and n+1.
-/

namespace GI.LogSquared.Classical.Natural.Sums
open Matrix Module

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (ρ : G →* (V ≃ₗ[K] V)) {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (l : Dual (ZMod p) F) (rows : ∀ j, Enumeration (Ix j → F))
    (prime : Enumeration (ZMod p))

def walk : (n : ℕ) → (SpecialLinearGroup (Unit ⊕ Ix n) F →* G) →
    List V → Plan G V (List V)
  | 0, _, s => .done s
  | n+1, e, s =>
    (projectList (e.comp radical) (coordinate (ι := Ix n) l) (fun _ => 1) (rows (n+1)) prime s).bind
      (walk n (e.comp levi))

def bill (q p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => q^(n+2)*2+p*3+1 + bill q p n

theorem walk_spec (n : ℕ) (e : SpecialLinearGroup (Unit ⊕ Ix n) F →* G) (s : List V) :
    Counted (service ρ) (walk l rows prime n e s)
      (scan l n (Pair.ofFull (ρ.comp e)) s) (s.length*bill (Fintype.card F) p n) := by
  induction n generalizing s with
  | zero => exact Counted.ret _ _ _
  | succ n ih =>
    let P : Pair (Unit ⊕ Ix n) F K V := Pair.ofFull (ρ.comp e)
    have a := projectList_spec ρ (e.comp radical) (coordinate (ι := Ix n) l)
      (fun _ => 1) (rows (n+1)) prime s
    rw [Fintype.card_fun,ix_card] at a
    have hlen : (pass l P s).length = s.length := by
      simp only [pass]
      split <;> simp
    have b := ih (e.comp levi) (pass l P s)
    rw [hlen] at b
    rw [bill,Nat.mul_add,walk]
    refine a.bind ?_
    exact b

theorem bill_le {q p : ℕ} (hq : 0 < q) (hp : p ≤ q) (n : ℕ) :
    bill q p n ≤ n * (6*q^(n+1)) := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have a := Nat.pow_le_pow_right hq (show n+1 ≤ n+2 by omega)
    have b := Nat.pow_le_pow_right hq (show 1 ≤ n+2 by omega)
    rw [pow_one] at b
    rw [bill,Nat.succ_mul,show n+1+1 = n+2 by rfl]
    exact Nat.add_le_add (by omega) (ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)))
      |>.trans_eq (Nat.add_comm _ _)

end GI.LogSquared.Classical.Natural.Sums

