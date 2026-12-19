import GIReduce.Auxiliary.SingleExponential.Forest.Inspect

/-!
# Following a single chain of forest splits

For a prescribed character only one subgroup is needed. The chain
keeps the seed of each split and discards the tails. Its length and
the accumulated index are both paid for by the original forest.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Reduction

open Recursion Forest

variable {q : Instance} (x : Frame history q)

local instance : Finite q.G := q.D.finite

abbrev bank := history.bank q x.K x.forest

def step := (inspect x).elim Split.seed (fun _ => x)

abbrev run (n : ℕ) := step^[n] x

theorem advance (n : ℕ) : run x (n+1) = step (run x n) :=
  Function.iterate_succ_apply' _ _ _

theorem cost (n : ℕ) :
    (run x n).K.index * 2 ^ bank (run x n) ≤ x.K.index * 2 ^ bank x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [advance,step]
    cases inspect (run x n) with
    | inr _ => exact ih
    | inl b =>
      apply le_trans _ ih
      change b.L.index * 2 ^ history.bank q b.L b.forest ≤ _
      rw [← Subgroup.relIndex_mul_index b.proper.le,Nat.mul_comm _ (run x n).K.index,
        Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ b.charge

theorem drop (b : Split x) : bank b.seed < bank x := by
  have hp : 0 < b.L.relIndex x.K := (b.L.subgroupOf x.K).index_pos
  have hn : b.L.relIndex x.K ≠ 1 := mt Subgroup.relIndex_eq_one.mp b.proper.not_ge
  have h : 2 ^ (bank b.seed + 1) ≤ 2 ^ bank x := by
    rw [pow_succ',bank]
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ b.L.relIndex x.K)).trans b.charge
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem terminal (d : Displayed x) : Series x.K := by
  cases d with
  | trivial h => exact Series.trivial _
  | product _ _ a _ _ _ _ => exact a.series.transport (actionEquiv x).symm

theorem series {n : ℕ} (h : bank x ≤ n) : Series (run x n).K := by
  induction n generalizing x with
  | zero =>
    cases inspect x with
    | inl b => exact False.elim ((drop x b).not_ge (h.trans (Nat.zero_le _)))
    | inr d => exact terminal x d
  | succ n ih =>
    change Series (run (step x) n).K
    unfold step
    cases e : inspect x with
    | inl b => exact ih b.seed (Nat.le_of_succ_le_succ ((drop x b).trans_le h))
    | inr d =>
      have he : step x = x := by rw [step,e]; rfl
      have hs := terminal x d
      change Series (step^[n] x).K
      rwa [Function.iterate_fixed he n]

variable (q) (s : List q.G) (ht : listGroup s = ⊤)

def result := run (Frame.initial history q s ht) (242 * q.degree)

theorem index : (result q s ht).K.index ≤ 2 ^ (242 * q.degree) := by
  let y := Frame.initial history q s ht
  have h := cost y (242 * q.degree)
  have hz : y.K.index = 1 := Subgroup.index_top
  rw [hz,one_mul] at h
  exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (h.trans
    (Nat.pow_le_pow_right (by decide) (history.bound q y.K y.forest y.valid)))

theorem normalized : Series (result q s ht).K :=
  series _ (history.bound _ _ _ (Frame.initial history q s ht).valid)


end GI.Auxiliary.SingleExponential.Central.Reduction
