import Isomorphism.First.Alternative.Candidate.Source.Registered

/-!
# Independent checks for the synchronous source compiler

The example visits both sides of a branch in a loop. The first side
calls an echo service and the other consumes the remaining bit. The
saved word contains the parent degree, four control bits and one data
bit. The full trace includes packing and restoring this word over a
nonempty stack suffix.
-/

namespace GI.Verification.CandidateSourceAudit

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Candidate.Source

namespace Example

def source : Block :=
  .seq (.basic (.op (.push 30 true)))
    (.seq (.loop (.nonempty 0)
      (.branch (.top 0) (.seq .call (.basic (.op (.pop 0)))) (.basic (.op (.pop 0)))))
      (.basic (.op (.pop 30))))

def initial : State := ((State.initial [true,false]).set 28 [false,true,true]).set 29 [true,false]

def body : Code := lower 1 source

def echo : Program :=
  .seq body.enter (.seq (.op (.pop 31))
    (.seq (Driver.save 30 28 31) (.seq (.op (.pop 28))
      (.seq (Driver.restore 30 28 31) body.resume))))

def observe (p : Program) (fuel : ℕ) :=
  (RAM.run fuel ⟨[p],initial⟩).map fun z =>
    (z.1,[z.2.reg 0,z.2.reg 27,z.2.reg 28,z.2.reg 29,z.2.reg 30,z.2.reg 31,z.2.reg 32])

theorem suspension :
    observe body.enter 52 = none ∧
    observe body.enter 53 = some (53,[[true,false],[],[false,true,true],[true,false],
      [true,false,true,false,false,false,true],[true],[]]) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem resumption :
    observe echo 367 = none ∧
    observe echo 368 = some (368,[[],[false],[false,true,true],[true,false],[],[],[]]) := by
  decide

end Example

theorem overhead {X E : Type*} {C : Channel X E} {p : Block} {s t : Stores E}
    {l : List X} {n : ℕ} (h : Eval C p s t l n) :
    (∀ a, ∃ m, Block.Eval (C.port a) p (s a) (t a) m l ∧ m + l.length ≤ n) ∧
    l.length ≤ n ∧
    Path C (compile C.saved C.stop p).resume (compile C.saved C.stop p).enter
      s t l (factor p * n) :=
  ⟨h.synchronous,h.length_le,h.path⟩

theorem source_price {k : ℕ} {M : Graph.Strategy} (S : Algorithm k M) :
    S.expansion.body = wrap k (compile (29+k) (30+k) S.code) ∧
      S.expansion.A = factor S.code * S.A + 20*(S.A+1) ∧ S.expansion.b = S.b+1 :=
  S.compiled

#print axioms Example.suspension
#print axioms Example.resumption
#print axioms overhead
#print axioms retain_run
#print axioms suspend_run
#print axioms restart_run
#print axioms dialogue
#print axioms Algorithm.expansion
#print axioms source_price
#print axioms GI.blocksProgram_bound
#print axioms GI.main_of_models_and_blocks

end GI.Verification.CandidateSourceAudit
