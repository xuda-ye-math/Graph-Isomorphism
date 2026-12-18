import GIReduce.Table.Quartic.Canonical

/-!
# Dimensions of the recovered label action

Every seed contributes one cluster per factor and exactly one point per
group element in each of those clusters. All points are active. These
bounds apply before the inert copies used in the final dispatch.
-/

namespace GI.Tables.Fixed.Quartic.Canonical

open GI.Quartic GI.Tables.Fixed.Radical GI.Tables.Label

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x}

theorem points (r : Rates) (step : Step B U) :
    (marking step).points = (Column.locate (locator r d) step).1.space.action := rfl

theorem parent (step : Step B U) (i : Fin (marking step).n) :
    (marking step).layer.parent i =
      Columns.column (n := step.context.seed.order) (a := step.context.seed.numbered.count) i := rfl

variable (l : List (Column B (exponent d)))

theorem active : (marks l).active = Finset.univ := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    change Fin ((marking c.step).n + (marks cs).n) at i
    rcases Marking.Join.cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ((marking c.step).mem_left (marks cs) j).mpr (Finset.mem_univ _)
    exact ((marking c.step).mem_right (marks cs) j).mpr (ih.symm ▸ Finset.mem_univ _)

theorem degree : (marks l).n ≤ ((marks l).m - 1) * requestScale d + 1 := by
  have hm (u : List (Column B (exponent d))) : 1 ≤ (marks u).m := by
    induction u with
    | nil => exact le_rfl
    | cons c cs ih => exact ih.trans (Nat.le_add_left _ _)
  induction l with
  | nil => exact Nat.le_add_left _ _
  | cons c cs ih =>
    let n := c.step.context.seed.numbered.count
    change n * c.step.context.seed.order + (marks cs).n ≤
      (n + (marks cs).m - 1) * requestScale d + 1
    rw [Nat.add_sub_assoc (hm cs),Nat.add_mul,Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left n (seed_order _)) ih

variable (z : State x (exponent d)) (hz : Canonical z)

include hz in
theorem clusters_eq : (marks z.columns).m = (z.columns.map Column.count).sum + 1 := by
  unfold Canonical at hz
  revert hz
  induction z.columns with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro h
    obtain ⟨he,hcs⟩ := List.forall_mem_cons.mp h
    obtain ⟨U,step,chart⟩ := c
    dsimp only at he
    rw [he,List.map_cons,List.sum_cons,Nat.add_assoc,← ih hcs]
    rfl

include hz in
theorem dimensions :
    (marks z.columns).m ≤ 13 * Nat.clog 2 x.b + 1 ∧
    (marks z.columns).n ≤ 13 * Nat.clog 2 x.b * requestScale d + 1 := by
  have h := (clusters_eq z hz).le.trans (Nat.add_le_add_right z.width_uniform 1)
  exact ⟨h,(degree z.columns).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)⟩

end GI.Tables.Fixed.Quartic.Canonical
