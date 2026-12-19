import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Installed

/-!
# The vector replay consumes no external point-order or index promise
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorOrderAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs

theorem reached (main : GI.CFSG.Factors) {d : ℕ} {hd : 5 ≤ d}
    (a : Invocation (installedAt main d hd)) {z : a.X.Job} (hz : a.reached z)
    (tag : (packetAt z).kind = .vector) {q : GI.Quartic.Large.Linear.Jobs.Transport.Query}
    (eq : (packetAt z).word = q.word) : q.N.points.Nodup := by
  have h := VectorRAM.Ordered.packet a (vector_order main a) hz tag
  rw [eq] at h
  exact h.nodup

theorem remaining (main : GI.CFSG.Factors)
    (walk : VectorRAM.Core.Computes) (large : VectorRAM.Endgame.Overflow main)
    (divide : VectorRAM.Division) : ScriptFor main .vector :=
  vector_of_overflow main walk large divide

#print axioms reached
#print axioms VectorRAM.Endgame.Input.small
#print axioms VectorRAM.Endgame.small_terminal
#print axioms remaining

end GI.Verification.QuarticVectorOrderAudit
