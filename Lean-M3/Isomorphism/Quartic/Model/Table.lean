import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Physical
import Isomorphism.Quartic.Graph.Lower.Complete

/-!
# Graph execution with the full table traversal

A single fixed register count covers both table loops. No table
machine or table complexity premise is required.
-/

namespace GI.Quartic.Model

open GI.Faithful.Ordinary

noncomputable def reserve (r : Tables.Rates) := 40 + max 25 (Table.Transitive.width r)

theorem reserve_min (r : Tables.Rates) : 65 ≤ reserve r :=
  Nat.add_le_add_left (le_max_left 25 _) 40

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ) (hm : reserve r ≤ m)
    (Q : Large.Entry.Replay m (solvers main A))
    (L : RAM.QuarticProjection.Layers m (projections main base k e))

theorem prepared_window :
    HasWindow (layerProgram m r (Table.prepared 40 m r hm).code Q.code L.code) :=
  entry_window main A e ((reserve_min r).trans hm) (Table.prepared 40 m r hm) Q L

include hm Q L in
theorem uniform_of_programs : UniformQuarticGI :=
  (prepared_window main A e hm Q L).uniform

theorem fixed_programs (Q : Large.Entry.Replay (reserve r) (solvers main A))
    (L : RAM.QuarticProjection.Layers (reserve r) (projections main base k e)) :
    HasWindow (layerProgram (reserve r) r
      (Table.prepared 40 (reserve r) r le_rfl).code Q.code L.code) :=
  prepared_window main A e le_rfl Q L

end GI.Quartic.Model
