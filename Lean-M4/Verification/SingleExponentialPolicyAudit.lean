import GIReduce.Bound.SingleExponential.Ordinary.Charts
import Isomorphism.SingleExponential.Ordinary.Entry.Replay
import Lean

/-!
# Choice of the ordinary solver at each of the three chart sites
-/

open Lean

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := `GI.SingleExponential.Frames.installed
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut n : ℕ := 0
  for _ in [:50000] do
    let some x := todo.head? | break
    todo := todo.tail
    if seen.contains x then continue
    seen := seen.insert x
    n := n + 1
    if x == `GI.Vector.Affine.Job.Seed.Policy.direct then
      throwError "Legacy policy reached"
    let some info := env.find? x | throwError "Missing declaration {x}"
    let some body := info.value? | continue
    for y in body.getUsedConstants do
      if (`GI).isPrefixOf y && !seen.contains y then
        todo := y :: todo
  unless todo.isEmpty do throwError "Traversal incomplete"
  for k in [`GI.SingleExponential.Frames.continuation,
            `GI.Vector.Affine.Job.Seed.Charts.policy,
            `GI.Vector.Affine.Job.Seed.selectedTable,
            `GI.Vector.Affine.Job.Seed.singleExponentialService,
            `GI.Faithful.Ordinary.Elementary.Available.perfect,
            `GI.Faithful.Ordinary.OrbitSolver.useTable,
            `GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration.simpleDirect,
            `GI.SingleExponential.Frames.structuralCells] do
    unless seen.contains k do throwError "Missing implementation {k}"
  logInfo m!"Visited {n} implementation dependencies and all three selected chart sites."
  for decl in [root,`GI.SingleExponential.Frames.installed_correct,
      `GI.SingleExponential.Frames.installed_priced,`GI.SingleExponential.Frames.replay] do
    for a in ← collectAxioms decl do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"Axioms checked for {decl}."

