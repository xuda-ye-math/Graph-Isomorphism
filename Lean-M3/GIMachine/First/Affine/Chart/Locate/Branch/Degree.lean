import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic
import GIMachine.First.Affine.Chart.Locate.Support
import GIMachine.First.Affine.Chart.Locate.Order

/-!
# Recovering the natural degree in the bounded branch

At a proposed degree the factorial is capped at one more than twice
the represented group order. Equality with twice the order is unchanged.
Only the unique matching degree contributes to the bounded sum.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Branch

open Formula Image Atom GI.Tables.Fixed.Recognition

theorem degree_sum {d v r : ℕ} (hv : 5 ≤ v) (hd : v ≤ d) (hr : r = v.factorial) :
    (∑ i ∈ Finset.range (d+1),
      if 5 ≤ i then (if min (r+1) i.factorial = r then i else 0) else 0) = v := by
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left hv, ← hr, min_eq_right (by omega), ite_eq_left rfl]
  intro i _ hne
  by_cases hi : 5 ≤ i
  · have ht : min (r+1) i.factorial ≠ r := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := (Nat.factorial_lt (by omega : 0 < i)).mpr hl
        omega
      · have := (Nat.factorial_lt (by omega : 0 < v)).mpr hl
        omega
    rw [ite_eq_left hi, ite_eq_right ht]
  · rw [ite_eq_right hi]

variable {α : Type} {Γ : Context α} {d v r : α → ℕ}

theorem recover_degree (hd : Num Γ d) (hr : Num Γ r)
    (hv : ∀ a, 5 ≤ v a) (hle : ∀ a, v a ≤ d a) (he : ∀ a, r a = (v a).factorial) :
    Num Γ v := by
  have i := Num.index Γ
  have hf := factorial (hr.lift.add (Num.const _ 1)) i
  have matchDegree := hf.iteEq hr.lift i (Num.const _ 0)
  exact (Num.sum' (hd.add (Num.const _ 1))
    ((Num.const Γ.bind 5).iteLe i matchDegree (Num.const _ 0))).congr
      (fun a => degree_sum (hv a) (hle a) (he a))

theorem degree_num (u : α → View) (s : ∀ a, List (u a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (hm : ∀ a, Model (u a).G (d a))
    (hd : Num Γ d) (ho : Num Γ (fun a => (u a).D.order (s a))) :
    Num Γ (fun a => (degree (u a).D (s a) (hs a) (hm a)).val) := by
  refine recover_degree hd ((Num.const Γ 2).mul ho)
    (fun a => (degree _ _ (hs a) (hm a)).property.1)
    (fun a => (degree _ _ (hs a) (hm a)).property.2.1) ?_
  intro a
  rw [order_eq (u a).D (s a) (hs a)]
  exact (degree _ _ (hs a) (hm a)).property.2.2

theorem compare_limit {m : α → ℕ} (hv : Num Γ v) (hm : Num Γ m) :
    Num Γ (fun a => bit (limit (v a) < m a)) := by
  have hl := capped_limit hm hv
  apply (hl.iteLt hm (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  by_cases ht : limit (v a) < m a
  · rw [bit_true ht, min_eq_right ht.le, ite_eq_left ht]
  · rw [bit_false ht, min_eq_left (le_of_not_gt ht), ite_eq_right (lt_irrefl _)]

end GI.RAM.First.Affine.Chart.Locate.Branch
