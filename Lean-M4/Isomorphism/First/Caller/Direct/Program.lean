import Isomorphism.First.Caller.Direct.Local
import Isomorphism.First.Caller.Factor.Realization

/-!
# Direct primitive dispatch from the one labelled joint service

Question annotations are reindexed to the outer degree allowance.
No changes to the raw questions, answers or machine instructions
are made by that reindexing.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k a : ℕ} {r : Rates} {aut : AutFamily a}
    (J : FactorRoutine) (B : JointBlock deg k r aut)

def build : DirectBlock deg k r aut where
  code := program deg J B.code
  A := (bill_le J B).choose
  b := (bill_le J B).choose_spec.choose
  run := by
    intro d hd w h hf f hv x hx F ha D s hs ht hr
    let b := localRates r a
    let g := induced (r := b) w h hf 13 f
    have hg := induced_good (r := b) w h hf 13 f hv
    let P := compacted r hd (aut d hd) x F ha
    have hp : 0 < work w h hf g x P := by unfold work cost; omega
    have step := local_run J B hd w h hf g hg x hx ha s hs ht hr
    have up := shift_run (r := b) w h hf 13 f P step
    have he : D = shifted w h hf 13 P := direct_eq r hd (aut d hd) x F ha
    erw [he,shift_work (r := b) w h hf 13 f P x]
    have eq : (shifted w h hf 13 P).run f = P.run g :=
      Fixed.Power.resize_run _ _ _ _ _ _ _
    erw [eq]
    exact up.mono ((bill_le J B).choose_spec.choose_spec _ hp)

def directBlock := build factorRoutine B

theorem directBlock_code :
    (directBlock B).code = program deg factorRoutine B.code := rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
