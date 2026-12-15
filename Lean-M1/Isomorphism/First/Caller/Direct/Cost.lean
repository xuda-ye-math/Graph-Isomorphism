import Isomorphism.First.Caller.Direct.Interface
import GIMachine.First.Stage.Price

/-!
# Pricing the three parts of the direct branch

The exact lower and upper lists are obtained by a fixed factor
procedure. Its own execution bound controls their output length.
The same argument with ordered calls covers the uncompressed reply,
so no size promise is imposed on the joint service's answer.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.Tables
open GI.RAM.First.Restrict (compressFee compressCell)

variable {deg k d a : ℕ} {r : Rates} {aut : AutFamily a}
    (J : FactorRoutine) (B : JointBlock deg k r aut)

def inputBound (N : ℕ) := 2 * (16*N)^28

def factorFee (N : ℕ) := J.A * (inputBound N)^J.b

def rawBound (N : ℕ) := inputBound N + factorFee J N + B.A*N^B.b + N^7

def bill (N : ℕ) :=
  1 + (1 + factorFee J N + B.A*N^B.b) + compressFee (slot deg+30) (rawBound J B N)

theorem bill_poly : Poly (bill J B) := by
  have hi := (Poly.const 2).mul (First.Stage.power ((Poly.const 16).mul Poly.input) 28)
  have hj := (Poly.const J.A).mul (First.Stage.power hi J.b)
  have hb := (Poly.const B.A).mul (First.Stage.power Poly.input B.b)
  have hr := ((hi.add hj).add hb).add (First.Stage.power Poly.input 7)
  have hc := (First.Restrict.fee_poly (slot deg+30)).comp hr
  exact ((Poly.const 1).add (((Poly.const 1).add hj).add hb)).add hc

theorem bill_le : ∃ C e : ℕ, ∀ N, 0 < N → bill J B N ≤ C*N^e := by
  obtain ⟨c,e,h⟩ := bill_poly J B
  refine ⟨c*2^e,e,fun N hN => (h N).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def tail (deg : ℕ) := First.relocate 0 (slot deg) (compressCell (slot deg+30))

def program (deg : ℕ) (J : FactorRoutine) (block : Block) :=
  Block.seq (.seq (.basic (J.program (deg+13))) block) (.basic (tail deg))

variable {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (F : Fixed.First (Fixed.task x).image)

theorem input_length (hx : x.Valid) {N : ℕ}
    (hn : span (w.firstBase h hf) (w.firstTable h hf) ≤ 16*N) :
    (factorInput (Fixed.task x) F x.restricted).length + 2 ≤ inputBound N := by
  have h₁ := (first_size x F).trans (Nat.pow_le_pow_left hn _)
  have h₂ := (adjust_size x hx).trans (Nat.pow_le_pow_left hn _)
  change (firstData F ++ adjustOutput x).length + 2 ≤ _
  rw [List.length_append,inputBound]
  omega

theorem tail_run (z : Answer x.acting) {N : ℕ} (hz : (rawAnswer x z).length ≤ N)
    (s : State) (hs : (localPort (deg+13)).prepared d s) :
    RunsTo (tail deg) (s.set 0 (rawAnswer x z))
      (s.set 0 (AdjustedBlock.answer x (shrink x.scope.base z)))
      (compressFee (slot deg+30) N) := by
  let u := z.map (GeneratorCoset.project x.scope.base.action)
  have eq : First.Restrict.compactBits u = AdjustedBlock.answer x (shrink x.scope.base z) := by
    cases z with
    | none => rfl
    | some y =>
      simp only [u,First.Restrict.compactBits,Window.compact,AdjustedBlock.answer,
        shrink,Option.map_some,GeneratorCoset.project,Fibers.compress_map]
  have he (i : ℕ) (hi : slot deg ≤ i) : (s.set 0 (rawAnswer x z)).reg i = [] := by
    rw [State.set_other _ (show i ≠ 0 by unfold slot at hi; omega)]
    exact hs.1 i (.inr hi)
  have ht := First.relocate_run 0 (slot deg) _ _ _ _
    (First.Restrict.compressCell_run (slot deg+30) u hz)
    (s.set 0 (rawAnswer x z)) (State.set_here ..) he (by unfold slot; omega)
  rw [State.set_set,eq] at ht
  exact ht

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
