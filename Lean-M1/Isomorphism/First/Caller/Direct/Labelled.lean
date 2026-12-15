import Isomorphism.First.Caller.Direct.Prepared
import Isomorphism.First.Caller.Direct.Program

/-!
# Combining numerical labels with the active-label service

The label generator receives the genuine input and runs before the
first call. Its accounting uses the actual preparation charge of
the successful order locator.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.Tables

variable {deg k a : ℕ} {r : Rates} {aut : AutFamily a}
    (L : Labeler r aut) (B : Labelled deg k r aut)

def jointProgram (deg : ℕ) (L : Labeler r aut) (block : Block) :=
  Block.seq (.basic (enter L deg)) block

def jointFee (N : ℕ) := 1 + enterFee L deg (16*N) + B.A*N^B.b

theorem jointFee_poly : Poly (jointFee L B) := by
  have hi := (Poly.const 16).mul Poly.input
  have hl := (Poly.const (L.A (slot deg+30))).mul (First.Stage.power hi L.b)
  have he := ((Poly.const 30).add ((Poly.const 23).mul (First.Stage.power hi 29))).add
    ((Poly.const 11).mul hl)
  exact ((Poly.const 1).add he).add ((Poly.const B.A).mul (First.Stage.power Poly.input B.b))

theorem jointFee_le : ∃ C e : ℕ, ∀ N, 0 < N → jointFee L B N ≤ C*N^e := by
  obtain ⟨c,e,h⟩ := jointFee_poly L B
  refine ⟨c*2^e,e,fun N hN => (h N).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def jointBlock : JointBlock deg k r aut where
  code := jointProgram deg L B.code
  A := (jointFee_le L B).choose
  b := (jointFee_le L B).choose_spec.choose
  run := by
    intro d hd w h hf f hv x hx F ha D s hs ht hr
    have he := enter_run L hd w h hf x F ha hx s hs
      (setup_le (aut := aut) hd w h hf f x F ha)
    have hb := B.run d hd w h hf f hv x hx ha s hs ht hr
    have hp : 0 < work w h hf f x D := by unfold work cost; omega
    exact (LocalRun.after he hb).mono ((jointFee_le L B).choose_spec.choose_spec _ hp)

def fromLabels := directBlock (jointBlock L B)

theorem fromLabels_code :
    (fromLabels L B).code = program deg factorRoutine (jointProgram deg L B.code) := rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
