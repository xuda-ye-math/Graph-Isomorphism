import Isomorphism.First.Caller.Listed.Resolved
import Isomorphism.First.Caller.Meet.Realization
import GIMachine.First.Listed.Pack.Result
import GIMachine.First.Listed.Merge.Result
import GIMachine.First.Seed.Program

/-!
# The listed-branch program

All closed routines and both loops are fixed before the input is
known. The remaining port is the same raw intersection port used
by one pairwise meet, with the identical request trace.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.Tables

noncomputable def build (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) : ListedBlock deg k r :=
  assemble First.Listed.Pack.packer First.Seed.solver
    (Orbits.Meet.build (deg+20) k r (by omega)) First.Listed.Merge.merger

theorem available (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) : Nonempty (ListedBlock deg k r) :=
  ⟨build deg k r hk⟩

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
