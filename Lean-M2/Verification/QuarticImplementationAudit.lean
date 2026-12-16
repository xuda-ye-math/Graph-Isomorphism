import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Independent

/-!
# The three outstanding program families

The execution logs and the fee of the active arm are unchanged on
embedding it in any full controller with that arm.
-/

namespace GI.Verification.QuarticImplementation

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.Model.Reduced.Installed GI.Quartic.Large.Linear

variable (main : GI.CFSG.Factors)

example : InitializersExist main ↔
    ∃ first last : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        Comparison.Starts (a.site y) first last GI.Quartic.Table.reserve ((layerRoutine main).fee N) N :=
  Iff.rfl

example : ActiveRoutineExists main ↔
    ∃ v : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y → EquationsAt main v (a.site y) N :=
  Iff.rfl

example (B : StartRoutines) (a : Site) (N : ℕ) :
    EquationsAt main B.active a N ↔ a.VisibleEquations GI.Quartic.Table.reserve (startController main B) N :=
  ⟨fun h => ⟨h.direct, h.copy⟩, fun h => ⟨h.direct, h.copy⟩⟩

example : AuxiliaryBlocksExist main ↔
    ∃ (blocks : Jobs.Kind → Block) (C r : ℕ),
      ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → Jobs.Visible.ActiveCases a GI.Quartic.Table.reserve blocks (C * N ^ r) :=
  Iff.rfl

example : (∃ B, StartsReady main B) ↔
    InitializersExist main ∧ ActiveRoutineExists main ∧ AuxiliaryBlocksExist main :=
  implementations_iff main

example : InitializersExist main → ActiveRoutineExists main →
    AuxiliaryBlocksExist main → UniformFPTGI :=
  fpt_of_implementations main

#check fpt_of_implementations
#print axioms implementations_iff
#print axioms fpt_of_implementations

end GI.Verification.QuarticImplementation
