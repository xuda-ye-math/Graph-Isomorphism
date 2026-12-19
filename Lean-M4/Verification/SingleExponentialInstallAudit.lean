import Isomorphism.SingleExponential.Ordinary.Install
import Lean

/-!
# Implementation, pricing and replay of the installed ordinary solver
-/

namespace GI.SingleExponential.Frames

open GI.Quartic.OrdinaryRAM GI.Quartic.Model.Reduced.Installed
open GI.RAM.Auxiliary.SingleExponential (Solver Physical)
open GI.Vector.Affine.Job.Seed

variable (main : GI.CFSG.Factors) (aux : Solver) (valid : Physical aux) (d : ℕ) (hd : 5 ≤ d)

example :
    letI := Timing.chart main aux valid
    Timing.work d = 2 ^ d ∧ Timing.policy d = (charts main aux d).policy :=
  ⟨rfl,rfl⟩

example :
    letI := GI.Vector.Affine.Frame.Chief.shortCells aux
    letI := structuralCells (β := 1)
    letI := Timing.chart main aux valid
    installedResume (installedAt main d hd) = continuation main aux base 0 hd := rfl

example {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job M}
    (w : x.Seed) (hs : M.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal M.action x.f) :
    letI := Timing.chart main aux valid
    letI := Timing.policy d
    w.selectedTable hs hn =
      (w.singleExponentialService (w.label 1) aux main.aut hs hn).ordinaryTable := rfl

end GI.SingleExponential.Frames

namespace GI.Verification.OrdinaryInstallation

open GI.RAM.Auxiliary.SingleExponential (Solver Physical)

example : GI.CFSG.Factors → ∀ aux : Solver, Physical aux → UniformSingleExponentialGI :=
  @GI.SingleExponential.of_physical_auxiliary

example (h : GI.CFSG) (aux : Solver) (physical : Physical aux) : UniformSingleExponentialGI :=
  GI.SingleExponential.of_physical_auxiliary h.factors aux physical

end GI.Verification.OrdinaryInstallation

open Lean

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  for (machine,roots) in [(false,[`GI.SingleExponential.Frames.installed,
      `GI.SingleExponential.Frames.installed_correct,`GI.SingleExponential.Frames.installed_priced]),
      (true,[`GI.SingleExponential.Frames.shortReplay])] do
    let mut seen : NameSet := {}
    let mut todo := roots
    let mut n : ℕ := 0
    for _ in [:700000] do
      let some x := todo.head? | break
      todo := todo.tail
      if seen.contains x then continue
      seen := seen.insert x
      n := n + 1
      if [`GI.Vector.Affine.Frame.Chief.mixedCells,
          `GI.Quartic.OrdinaryRAM.Timing.direct,
          `GI.Quartic.OrdinaryRAM.Devices.visible,
          `GI.Quartic.OrdinaryRAM.Devices.ready,
          `GI.Quartic.OrdinaryRAM.Kernels.paid_run,
          `GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit.Input.given].contains x ||
          (!machine && x == `GI.Vector.Affine.Job.Seed.Policy.direct) then
        throwError "Legacy installation reached {x}"
      let some info := env.find? x | throwError "Missing declaration {x}"
      let some body := info.value? true | continue
      for y in body.getUsedConstants do
        if ((`GI).isPrefixOf y || (`_private.Isomorphism).isPrefixOf y ||
            (`_private.GIReduce).isPrefixOf y || (`_private.GIMachine).isPrefixOf y) &&
            !seen.contains y then todo := y :: todo
    unless todo.isEmpty do throwError "Traversal incomplete"
    let required := if machine then [
      `GI.SingleExponential.Frames.installed_resources,
      `GI.SingleExponential.Frames.installedReplay,`GI.SingleExponential.Frames.machine,
      `GI.SingleExponential.Frames.run_mixed,`GI.SingleExponential.Frames.replay_mixed,
      `GI.Quartic.OrdinaryRAM.Devices.visibleAt,`GI.Quartic.OrdinaryRAM.Kernels.visible_at,
      `GI.Quartic.OrdinaryRAM.Timing.chart,`GI.Vector.Affine.Frame.Chief.shortCells,
      `GI.Quartic.TableRAM.SingleExponential.matching,`GI.Quartic.TableRAM.SingleExponential.lifted,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.rendersAt_short,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential.renders_of_physical,
      `GI.RAM.First.Quartic.Inflation.Affine.Seed.Input.ordinaryRendered,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.Fields.visible,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.table_input,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.Given.seedPacket,
      `GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue.display,
      `GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue.Display.samples,
      `GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue.Display.transport,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit.Visible.singleExponential,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit.Section.adjusted_bound,
      `GI.Vector.Homogeneous.Split.Atoms.Slice.orbit_bound] else [
      `GI.SingleExponential.Frames.continuation,
      `GI.Vector.Affine.Job.Seed.Charts.policy,
      `GI.Vector.Affine.Job.Seed.selectedTable,
      `GI.Vector.Affine.Job.Seed.singleExponentialService,
      `GI.Faithful.Ordinary.Elementary.Available.perfect,
      `GI.Faithful.Ordinary.OrbitSolver.useTable,
      `GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration.simpleDirect,
      `GI.SingleExponential.Frames.structuralCells]
    for k in required do
      unless seen.contains k do throwError "Missing implementation {k}"
    logInfo m!"Visited {n} declarations for {roots}, checked {required.length} required dependencies."
  for decl in [`GI.SingleExponential.Frames.installed,`GI.SingleExponential.Frames.installed_correct,
      `GI.SingleExponential.Frames.installed_priced,`GI.SingleExponential.Frames.shortReplay,
      `GI.SingleExponential.of_physical_auxiliary] do
    for a in ← collectAxioms decl do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"Axioms checked for {decl}."

