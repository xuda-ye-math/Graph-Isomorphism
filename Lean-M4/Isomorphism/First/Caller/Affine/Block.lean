import Isomorphism.First.Caller.Affine.Rebase
import GIMachine.First.Affine.Radical.Result
import GIMachine.First.Affine.Refine.Program

/-!
# Entering the affine branch

After the radical profile and its complete lower series have been
computed, traversal needs only the encoded description and the
adjusted table. Both preparatory charges are retained in the final
time comparison. Every question is forwarded exactly once.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

open GI.RAM GI.RAM.First.Sweep GI.Tables GI.RAM.First.Affine

theorem refinement : RefinementComputer := ⟨Refine.ordered⟩

theorem assembly_bound {p A b C e N m : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (hp : p ≤ N^142) :
    1 + A*p^b + C*m^e ≤ (1+A+C) * N^(max (142*b) e) := by
  have h₀ : 0 < N := by omega
  have h₁ : 1 ≤ N^(max (142*b) e) := Nat.one_le_pow _ _ h₀
  have h₂ : A*p^b ≤ A*N^(max (142*b) e) := by
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.pow_le_pow_right h₀ (le_max_left _ _))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hp _
  have h₃ : C*m^e ≤ C*N^(max (142*b) e) := Orbits.scale hm h₀ (le_max_right _ _)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

variable {deg k a : ℕ} {r : Rates} {aut : AutFamily a} (J : RadicalComputer r aut)
    (T : Traverse deg k r aut)

def assemble : AffineBlock deg k r aut where
  code := .seq (.basic (Launch.program deg r aut J refinement)) T.code
  A := 1 + Launch.coefficient deg r aut J refinement + T.A
  b := max (142 * Launch.exponent deg r aut J refinement) T.b
  run := by
    intro d hd w h hf f hv x hx F ha D s hs ht hw
    let g : Replies w h hf (rates r a) := answers w h hf (r := rates r a) f
    let P := prepared r aut hd (Fixed.task x).image F ha
    let E := Fixed.Prefix.traverseRows hd (aut d hd) (Fixed.Prefix.merge r hd (aut d hd)) x P
    have begin_run := prepare_run hd x F ha deg r aut J refinement hx s hs ht
    have inner := T.run d hd w h hf g (answers_good w h hf (r := rates r a) f hv) x hx ha s hs ht hw
    have tail := transfer w h hf (r := rates r a) f E inner
    have done := LocalRun.after begin_run tail
    have hr : D.run f = E.run g :=
      Fixed.Power.resize_run (w.firstBase h hf) (rates r a) (w.firstTable h hf) 13
        (Fixed.Power.size (w.firstBase h hf) (w.firstTable h hf) 13) E f
    have hq : D.requests f = (resize w h hf E).requests f := rfl
    rw [hr,hq]
    apply done.mono
    refine assembly_bound (by unfold work cost; omega) ?_ (width_le w h hf x f D)
    change price w h hf (answers w h hf (r := rates r a) f) x E ≤ _
    refine (price_eq w h hf (r := rates r a) f x E).symm.le.trans ?_
    let N := (w.firstTable h hf).measure (w.firstBase h hf)
    let u := (w.firstTable h hf).measure (base w h hf)^2 * N^(Fixed.Prefix.baseRates r a).operation
    let v := P.price + N^(12+(Fixed.Prefix.baseRates r a).operation)
    exact (charge_le w h hf x f (resize w h hf E) u).trans (charge_le w h hf x f _ v)

def block (hf : First.Atom.GeneralFinder) (hc : CentralizerComputer r aut) :
    AffineBlock deg k r aut :=
  assemble (RadicalRun.computer r aut hf hc) T

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
