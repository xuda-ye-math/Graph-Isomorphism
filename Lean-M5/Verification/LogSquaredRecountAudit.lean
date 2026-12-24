import Isomorphism.LogSquared.Receipt

/-! # Replay checks and axiom reports for the transparent cost statement -/

open GI GI.RAM GI.LogSquared.Recount

example : (replay 3 ⟨[.seq (.op (.store 0 0)) (.op (.load 0 1))],
    State.initial [true,false,true]⟩).map (fun r =>
      (r.1.ticks,r.1.reads,r.1.writes,r.1.addressBits,r.1.total,r.2.reg 1)) =
    some (3,1,1,6,11,[true]) := rfl

example : (replay 7 ⟨[.loop (.nonempty 0) (.op (.pop 0))], State.initial [true,false,true]⟩).map
    (fun r => r.1.total) = some 7 := rfl

example : replay 6 ⟨[.loop (.nonempty 0) (.op (.pop 0))], State.initial [true,false,true]⟩ =
    none := rfl

#print axioms GI.exists_presentation
#print axioms GI.LogSquared.Recount.sameRun
#print axioms GI.LogSquared.Recount.recount_iff
#print axioms GI.LogSquared.Recount.single
#print axioms GI.LogSquared.Recount.squared
