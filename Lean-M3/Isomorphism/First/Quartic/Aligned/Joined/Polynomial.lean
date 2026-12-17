import Isomorphism.First.Quartic.Aligned.Joined.Execute

/-!
# Uniform polynomial for the whole controller

The dimensions and local subroutine budget enter the base additively.
The constants use only the fixed rank-selection code. No loop counter
or rank value enters the exponent.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined GI.Faithful.Linked

variable (root : Bits) (cost : ℕ) (r : Router) (s n : ℕ)

def scale := root.length+s+n+cost+2

def power := 3+5*r.power

def factor := 22+5*(9+r.factor*374^r.power)

private theorem scale_pos : 1 ≤ scale root cost s n := by unfold scale; omega

private theorem fuel_bound : Iteration.fuel s n ≤ 5*(scale root cost s n)^2 := by
  have h : (s+n)+(s+n) ≤ 2*scale root cost s n := by unfold scale; omega
  have a := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow] at a
  have p := Nat.pow_le_pow_left (scale_pos root cost s n) 2
  unfold Iteration.fuel
  omega

private theorem select_bound :
    selectCost root r s n ≤ (r.factor*374^r.power)*(scale root cost s n)^(1+5*r.power) := by
  let b := scale root cost s n
  have hb : 1 ≤ b := scale_pos root cost s n
  have h : root.length+s+n+2 ≤ b := by unfold b scale; omega
  have a := Nat.pow_le_pow_left h 5
  have p := Nat.pow_le_pow_left hb 5
  have q : 373*(root.length+s+n+2)^5+1 ≤ 374*b^5 := by omega
  unfold selectCost
  calc
    _ ≤ r.factor*(374*b^5)^r.power := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)
    _ = (r.factor*374^r.power)*b^(5*r.power) := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))

private theorem round_bound :
    1+roundCost root r cost s n ≤ (9+r.factor*374^r.power)*(scale root cost s n)^(1+5*r.power) := by
  have h : cost ≤ scale root cost s n := by unfold scale; omega
  have p := Nat.pow_le_pow_right (scale_pos root cost s n) (show 1 ≤ 1+5*r.power by omega)
  rw [pow_one] at p
  have hpos := scale_pos root cost s n
  have := select_bound root cost r s n
  rw [Nat.add_mul]
  unfold roundCost
  omega

theorem runCost_le : runCost root cost r s n ≤ factor r*(scale root cost s n)^power r := by
  let b := scale root cost s n
  have hb : 1 ≤ b := scale_pos root cost s n
  have h : cost ≤ b := by unfold b scale; omega
  have e : power r = 2+(1+5*r.power) := by unfold power; omega
  have p := Nat.pow_le_pow_right hb (show 1 ≤ power r by omega)
  rw [pow_one] at p
  have t : Iteration.fuel s n*(1+roundCost root r cost s n) ≤
      5*(9+r.factor*374^r.power)*b^power r := by
    apply (Nat.mul_le_mul (fuel_bound root cost s n) (round_bound root cost r s n)).trans
    rw [e,pow_add b 2]
    exact le_of_eq (Nat.mul_mul_mul_comm ..)
  change _ ≤ factor r*b^power r
  rw [factor,Nat.add_mul]
  unfold runCost fixedCost loopCost
  omega

end GI.Quartic.Joined
