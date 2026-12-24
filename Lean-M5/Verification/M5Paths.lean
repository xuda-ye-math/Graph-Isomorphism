import Lean.CoreM
import Lean.Util.FoldConsts

/-!
# Selected paths from the public M5 theorems

Scan the checked private declarations in reverse import order. A bit travels
from a root to a name only when that name occurs in the value of a reached
declaration. A table entry witnesses syntactic dependence. It does not say
that a particular execution makes a call, or prove a bound on its cost.
-/

set_option autoImplicit false
open Lean
namespace M5Paths

private def roots : Array Name := #[
  `GI.log_squared_full_joint_of_cfsg,
  `GI.log_squared_recount_of_cfsg,
  `GI.log_squared_explicit_of_cfsg,
  `GI.log_squared_vectors_of_cfsg,
  `GI.log_squared_all_vectors_of_cfsg,
  `GI.Verification.M5.checked,
  `GI.log_squared_ranges_of_cfsg,
  `GI.log_squared_services_of_cfsg,
  `GI.Verification.M5.signatures]

private def shared : Array Name := #[
  `GI.Degree.stringSolver_final,
  `GI.Faithful.Window.HJ.provider,
  `GI.LogSquared.Models.native_covers,
  `GI.LogSquared.Models.native_polar,
  `GI.RAM.LogSquaredWindow.cyclic,
  `GI.LogSquared.PartitionRAM.install,
  `GI.LogSquared.FrameRAM.Node.Cascade.uniform,
  `GI.LogSquared.FrameRAM.Node.PassiveView.numberedSolver,
  `GI.LogSquared.Wide.Wire.CoordinatePlay.StackRead.ProductRead.Query.renderClassified,
  `GI.LogSquared.Wide.Wire.LinearPlay.from_screens,
  `GI.LogSquared.Wide.Wire.LinearPlay.graph_and_child,
  `GI.Recovery.Service.joint,
  `GI.Recovery.Service.compile,
  `GI.RAM.Recovery.Transcript.compile,
  `GI.Recovery.listing_generates,
  `GI.Recovery.ExactTrials.generate,
  `GI.LogSquared.Expansion.Priced.cost,
  `GI.LogSquared.Expansion.Priced.tree,
  `GI.LogSquared.Positions.Mixed.Passive.DualAxis.RootFamily.trace_price,
  `GI.LogSquared.Wide.Wire.TablesRun.installed_tables,
  `GI.SingleExponential.installedSolver_physical]

private def extra : Array (Name × Array Name) := #[
  (`GI.log_squared_explicit_of_cfsg, #[
    `GI.LogSquared.Wide.Wire.LinearPlay.graph_and_explicit,
    `GI.LogSquared.Explicit.Wire.uniform]),
  (`GI.log_squared_vectors_of_cfsg, #[
    `GI.LogSquared.Wide.Wire.LeafPlay.vectors]),
  (`GI.log_squared_all_vectors_of_cfsg, #[
    `GI.LogSquared.Wide.Wire.LeafPlay.all_vectors,
    `GI.LogSquared.Wide.Wire.LeafPlay.Pair.play,
    `GI.LogSquared.Wide.Wire.LeafPlay.Pair.exactness,
    `GI.LogSquared.Wide.Wire.LeafPlay.Pair.child]),
  (`GI.log_squared_services_of_cfsg, #[
    `GI.LogSquared.Wide.Wire.LeafPlay.install]),
  (`GI.log_squared_ranges_of_cfsg, #[
    `GI.LogSquared.ranges,
    `GI.LogSquared.consequences,
    `GI.LogSquared.advertised_cost,
    `GI.LogSquared.window_cost,
    `GI.LogSquared.unrestricted_cost,
    `GI.LogSquared.shifted_cost]),
  (`GI.log_squared_recount_of_cfsg, #[
    `GI.LogSquared.Recount.sameRun,
    `GI.LogSquared.Recount.recount_iff]),
  (`GI.Verification.M5.checked, #[
    `GI.Verification.M5.literal_iff]),
  (`GI.Verification.M5.signatures, #[
    `GI.LogSquared.Wide.Wire.LeafPlay.reach,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.tensorProgram,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.embeddedRead,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.liftedBasis,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.exactProduct,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.survey,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.actRead,
    `GI.LogSquared.Wide.Wire.LeafPlay.Root.extraRead,
    `GI.LogSquared.Wide.Wire.LeafPlay.AlternatingRow.Access.dualInput,
    `GI.LogSquared.Wide.Wire.LeafPlay.AlternatingRow.Access.encode,
    `GI.LogSquared.Wide.Wire.LeafPlay.AlternatingRow.Access.natural,
    `GI.LogSquared.Alphabet.Seven.flag,
    `GI.LogSquared.Alphabet.Seven.fullTable])]

private abbrev Masks := Std.HashMap Name Nat

private def visit (data : ModuleData) (initial : Masks) : Masks := Id.run do
  let mut todo := #[]
  let mut here : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    here := here.insert c.name c
    if initial.contains c.name then todo := todo.push c.name
  let mut reached := initial
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some c := here[n]? | continue
    let some body := c.value? true | continue
    let mask := reached.getD n 0
    for dep in body.getUsedConstants do
      let before := reached.getD dep 0
      let after := before ||| mask
      if before != after then
        reached := reached.insert dep after
        if here.contains dep then todo := todo.push dep
  return reached

def scan (lib manifest : System.FilePath) : IO Unit := do
  let mut reached : Masks := {}
  for r in roots, i in [:roots.size] do
    reached := reached.insert r (2^i)
    IO.println s!"Column {i+1}: {r}"
  let mut seen : NameSet := {}
  for line in (← IO.FS.lines manifest).reverse do
    let n := line.toName
    if [`GraphIso, `Workspace].contains n.getRoot then continue
    let file := modToFilePath lib n "olean"
    let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
      OLeanLevel.private.adjustFileName file]
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing data: {n}")
    for c in data.constants do
      if roots.contains c.name && c.isTheorem then seen := seen.insert c.name
    reached := visit data reached
  for r in roots do
    unless seen.contains r do throw (IO.userError s!"Missing root: {r}")
  let mut marks := shared
  let mut required : Masks := {}
  for n in shared do
    required := required.insert n (2^roots.size - 1)
  for (root, names) in extra do
    let some i := roots.idxOf? root | throw (IO.userError s!"Unknown root: {root}")
    for n in names do
      required := required.insert n (2^i ||| 2^(roots.size - 1))
      marks := marks.push n
  IO.println "A plus marks a path through declaration values. A dot means no path was recorded."
  IO.println "A joint theorem can supply a path via a different conclusion."
  for n in marks do
    let m := reached.getD n 0
    let row := (List.range roots.size).map fun i => if m.testBit i then "+" else "."
    IO.println s!"{String.intercalate " " row}  {n}"
    let need := required.getD n 0
    unless (m &&& need) == need do
      throw (IO.userError s!"Missing required path to {n}")
  IO.println s!"Checked {roots.size} roots and {marks.size} selected dependencies."

end M5Paths

def main (args : List String) : IO Unit := do
  let [lib, manifest] := args |
    throw (IO.userError "Expected the isolated library and module list")
  M5Paths.scan lib manifest
