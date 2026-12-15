import GIReduce.Bound.Ordinary.Table.Local.Packet

/-!
# Simultaneous lift sizes on arbitrary reply traces

The graph used to invert a pair of projections has one generator
per original base generator. The first compression is performed
before lifting any answer coordinates. The allowance covers a lift
for every generator coordinate and every representative coordinate.
-/

namespace GI.Faithful.Ordinary.Table.Local.Split

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} (S : Split R)
    (w : Tables.Question d G)

theorem graph_length :
    (Lifts.graphList (S.embed w.extra) (addAuxiliary R w.extra).gens).length ≤ w.measure R := by
  rw [Lifts.graphList, List.length_map]
  exact w.problem.gens_le _

theorem graph_degree :
    s + w.extra.degree + (S.b + (S.auxiliary w.extra).degree) + 1 ≤ w.measure R ^ 2 := by
  have hh : s + w.extra.degree + w.problem.q + 2 ≤ w.measure R :=
    w.problem.header (addAuxiliary R w.extra)
  have hn : 16 ≤ w.measure R := w.problem.min_measure _
  have ht := S.top_le
  have hl := S.local_le
  rw [Nat.pow_two]
  apply le_trans _ (Nat.mul_le_mul_right _ (show 3 ≤ w.measure R by omega))
  change s + w.extra.degree + (S.b + (S.t + w.extra.degree)) + 1 ≤ _
  omega

theorem wreath_degree :
    w.problem.q + w.problem.q * (S.b + (S.auxiliary w.extra).degree) ≤ w.measure R ^ 3 := by
  have hq := (Table.inputs R w).2.2.1
  have hs := S.graph_degree w
  rw [Nat.add_comm, ← Nat.mul_succ]
  exact Size.mul (Size.one (le_of_lt hq))
    (show S.b + (S.auxiliary w.extra).degree + 1 ≤ w.measure R ^ 2 by omega)

variable (z : (S.request w).Reply) (y : GeneratorCoset (S.rebase w).problem.Source)

theorem before_lift (hy : Table.recover S.head (S.rebase w) z = some y) :
    y.generators.length ≤ w.measure R ^ 6 := by
  have hs : y.generators.length ≤
      (w.problem.q + w.problem.q * (S.b + (S.auxiliary w.extra).degree)) ^ 2 :=
    shrink_compact ((S.rebase w).problem.group (addAuxiliary S.head (S.auxiliary w.extra))) _ _ hy
  exact hs.trans ((Nat.pow_le_pow_left (S.wreath_degree w) 2).trans_eq
    (pow_mul (w.measure R) 3 2).symm)

theorem lifts_paid (hy : Table.recover S.head (S.rebase w) z = some y) (e : ℕ) :
    (w.measure R ^ 3 + w.problem.q * (y.generators.length + 1)) * w.measure R ^ e +
      (S.request w).measure ^ (8 + e) ≤ S.fee w e := by
  have hn : 2 ≤ w.measure R := (by decide : 2 ≤ 16).trans (w.problem.min_measure _)
  have hq := (Table.inputs R w).2.2.1
  have hy' : y.generators.length + 1 ≤ w.measure R ^ 7 :=
    Size.add hn (S.before_lift w z y hy) (Nat.one_le_pow _ _ (by omega))
  have hu : w.measure R ^ 3 ≤ w.measure R ^ 7 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  unfold fee
  rw [pow_add (w.measure R) 8 e]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply le_trans _ (Size.mul (Size.one hq) (le_refl (w.measure R ^ 7)))
  rw [Nat.succ_mul, Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hy') hu

end GI.Faithful.Ordinary.Table.Local.Split
