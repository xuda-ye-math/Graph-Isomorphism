import Isomorphism.First.Caller.Primitive.Branch

/-!
# The primitive service from the two first-factor cases

The fixed selector computes the projected generators, the exact
threshold and the commutativity bit. Its bill and the selected
branch's local work are charged once, preserving the ordered log.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k a : ℕ} {r : Rates} {aut : AutFamily a}
    (J : FinderRoutine) (Y : AffineBlock deg k r aut) (Z : DirectBlock deg k r aut)

def program (deg : ℕ) (J : FinderRoutine) (yes no : Block) :=
  Block.seq (.basic (selector deg J)) (select yes no)

def exponent := max (28 * power deg J) (branchPower Y Z)

def factor := 4 + rate deg J + branchRate Y Z

theorem price {m N : ℕ} (hn : 0 < N) (hm : m ≤ 16*N) :
    1 + rate deg J * (m^28)^power deg J +
      (3 + branchRate Y Z * N^branchPower Y Z) ≤
        factor J Y Z * 16^exponent J Y Z * N^exponent J Y Z := by
  rw [Nat.mul_assoc,← Nat.mul_pow,factor,Nat.add_mul,Nat.add_mul,← Nat.pow_mul]
  have hp : 0 < 16*N := by omega
  have hs := Orbits.scale (A := rate deg J) hm hp
    (show 28 * power deg J ≤ exponent J Y Z from le_max_left _ _)
  have hb := Orbits.scale (A := branchRate Y Z) (show N ≤ 16*N by omega) hp
    (show branchPower Y Z ≤ exponent J Y Z from le_max_right _ _)
  have he : 0 < (16*N)^exponent J Y Z := Nat.pow_pos hp
  omega

def adjusted : AdjustedBlock deg k (services r aut) where
  code := program deg J Y.code Z.code
  A := factor J Y Z * 16^exponent J Y Z
  b := exponent J Y Z
  run := by
    intro d hd w h hf f hv x hx D s hs ht ha hi
    obtain ⟨hc,hr,he,_⟩ := specification r aut hd w h hf f x
    refine ⟨_,hc,hr,?_⟩
    have start := selector_run deg J r hd (aut d hd) x hx s hs ht hi
    have step := branch_run Y Z hd w h hf f hv x hx s hs ht ha
    dsimp only at step
    rw [he] at step
    exact (LocalRun.after start step).mono
      (price J Y Z (positive r aut hd w h hf f x) (span_le r aut hd w h hf f x))

theorem adjusted_code :
    (adjusted J Y Z).code = program deg J Y.code Z.code := rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive
