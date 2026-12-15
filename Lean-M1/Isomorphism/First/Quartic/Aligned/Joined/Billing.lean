import Isomorphism.First.Quartic.Aligned.Joined.Integrated

/-!
# A uniform polynomial for physical controller costs

The exponent depends only on the four fixed local programs and the
router. The single raw routine allowance enters the base additively.
-/

noncomputable section

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined GI.RAM.QuarticJoined.Diagonal
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable (ops : Controller)

def Controller.degree :=
  1+5*(ops.ops.initial.power+ops.ops.prepare.power+ops.project.power+ops.restore.power)

def Controller.coeff :=
  2+ops.ops.initial.factor*36^ops.ops.initial.power+
    ops.ops.prepare.factor*250^ops.ops.prepare.power+
    ops.project.factor*177^ops.project.power+
    ops.restore.factor*146^ops.restore.power

def Controller.exponent := ops.degree * power ops.select

def Controller.constant := factor ops.select * ops.coeff^power ops.select

private theorem flat (n m a b p q : ℕ) (h : m ≤ n) (hn : 1 ≤ n) (hp : 5*p ≤ q) :
    a*(b*m^5)^p ≤ a*b^p*n^q := by
  calc
    _ = a*b^p*m^(5*p) := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h _).trans
      (Nat.pow_le_pow_right hn hp))

def allowance (root : Bits) (cost s n : ℕ) :=
  let m := root.length+s+n+2
  max (max (ops.ops.initial.factor*(36*m^5)^ops.ops.initial.power)
    (ops.ops.prepare.factor*(250*m^5)^ops.ops.prepare.power))
    (terminalCost root cost ops.project ops.restore s n)

theorem allowance_le (root : Bits) (cost s n : ℕ) :
    scale root (allowance ops root cost s n) s n ≤
      ops.coeff * (scale root cost s n)^ops.degree := by
  let b := scale root cost s n
  have hb : 1 ≤ b := by unfold b scale; omega
  have h : root.length+s+n+2 ≤ b := by unfold b scale; omega
  have hz : b ≤ b^ops.degree := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (show 1 ≤ ops.degree by
      unfold Controller.degree; omega)
  have hi := flat b _ ops.ops.initial.factor 36 ops.ops.initial.power ops.degree h hb
    (by unfold Controller.degree; omega)
  have hp := flat b _ ops.ops.prepare.factor 250 ops.ops.prepare.power ops.degree h hb
    (by unfold Controller.degree; omega)
  have hj := flat b _ ops.project.factor 177 ops.project.power ops.degree h hb
    (by unfold Controller.degree; omega)
  have hr := flat b _ ops.restore.factor 146 ops.restore.power ops.degree h hb
    (by unfold Controller.degree; omega)
  unfold Controller.coeff
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  unfold b scale at *
  simp only [allowance, terminalCost, acceptCost, rebuildCost]
  omega

theorem control_le (root : Bits) (cost s n : ℕ) :
    factor ops.select*(scale root (allowance ops root cost s n) s n)^power ops.select ≤
      ops.constant*(scale root cost s n)^ops.exponent := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (allowance_le ops root cost s n)
    (power ops.select))).trans ?_
  unfold Controller.constant Controller.exponent
  rw [Nat.mul_pow,pow_mul (scale root cost s n),← Nat.mul_assoc]

end GI.Quartic.Joined
