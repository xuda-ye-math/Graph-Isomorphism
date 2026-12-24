import Isomorphism.Recovery.Joint
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Independent readout of the complete graph program

Both subgroup equivalences sit outside the decision disjunction.
Read exactly the first machine's sign and optional map followed by
the two length-prefixed lists. Check the data path from one root.
-/

set_option autoImplicit false

namespace GI.Verification.FullProgram

open EnumerationEvaluator

def listBits {n : ℕ} (xs : List (Equiv.Perm (Fin n))) :=
  field xs.length ++ xs.flatMap fun (g : Equiv.Perm (Fin n)) =>
    field n ++ (List.ofFn g).flatMap fun i => field (i.val+1)

theorem list_eq {n : ℕ} (xs : List (Equiv.Perm (Fin n))) :
    listBits xs = LogSquared.generators xs := by
  simp [listBits,LogSquared.generators,labels]

theorem literal (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), ∀ n (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
      (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
      (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
      let w := field n ++ (rows r ++ rows s)
      let d := max (Finset.univ.sup fun i => (r i).length)
                   (Finset.univ.sup fun i => (s i).length)
      let limit := 2^(a*d) * (n+2)^b
      ∃ (c : ℕ) (t : RAM.State) (l u : List (Equiv.Perm (Fin n))),
        RAM.run limit ⟨[p],⟨fun i => if i = 0 then w else [],fun _ => false⟩⟩ = some (c,t) ∧
        w.length + c + (t.reg 1).length ≤ limit ∧
        l.length ≤ (n+1)^2 ∧ u.length ≤ (n+1)^2 ∧
        (∀ g : Equiv.Perm (Fin n), g ∈ Subgroup.closure {x | x ∈ l} ↔
          ∀ i j, G.Adj i j ↔ G.Adj (g i) (g j)) ∧
        (∀ g : Equiv.Perm (Fin n), g ∈ Subgroup.closure {x | x ∈ u} ↔
          ∀ i j, H.Adj i j ↔ H.Adj (g i) (g j)) ∧
        ((t.reg 1 = false :: (listBits l ++ listBits u) ∧
          ∀ g : Equiv.Perm (Fin n), ¬ (∀ i j, G.Adj i j ↔ H.Adj (g i) (g j))) ∨
         ∃ g : Equiv.Perm (Fin n),
           t.reg 1 = true :: (labels (List.ofFn g) ++ (listBits l ++ listBits u)) ∧
           ∀ i j, G.Adj i j ↔ H.Adj (g i) (g j)) := by
  obtain ⟨p,a,b,_,run⟩ := single_exponential_full_joint_of_cfsg h
  refine ⟨p,a,b,?_⟩
  intro n G H r s hr hs
  obtain ⟨c,t,hc,le,l,u,hl,hu,ok⟩ := run n G H r s hr hs
  exact ⟨c,t,l,u,hc,le,hl.1,hu.1,hl.2,hu.2,by rw [list_eq,list_eq]; exact ok⟩

open Lean

private def proofEdges (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo i => return ds ++ (i.all ++ i.ctors).toArray
  | .ctorInfo i => return ds.push i.induct
  | .recInfo r =>
    ds := ds ++ r.all.toArray
    for rule in r.rules do
      ds := (ds.push rule.ctor) ++ rule.rhs.getUsedConstants
    return ds
  | _ => return ds

/-- Traverse implementation dependencies inside the project. Imports
from Lean and Mathlib cannot point back into the local libraries. -/
private def requireUses (env : Environment) (start : Name) (targets : List Name) :
    Elab.Command.CommandElabM Unit := do
  if targets.isEmpty then return
  let mut needed := targets
  let mut pending := #[start]
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty && !needed.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if needed.contains n then needed := needed.erase n
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism].contains mod.getRoot do
      continue
    let some c := env.find? n | throwError "Missing declaration {n}"
    for dep in proofEdges c do
      if !seen.contains dep then pending := pending.push dep
  unless needed.isEmpty do throwError "No proof path from {start} to {needed}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `GI.single_exponential_full_joint_of_cfsg
  let some (.thmInfo theoremInfo) := env.find? root | throwError "Expected a theorem"
  let .forallE _ premise conclusion .default := theoremInfo.type | throwError "Expected CFSG"
  unless premise == mkConst `GI.CFSG && !conclusion.hasLooseBVars &&
      conclusion.isAppOf ``Exists && theoremInfo.levelParams.isEmpty do
    throwError "Unexpected premise or hidden argument"
  requireUses env root [
    `GI.SingleExponential.installedSolver_physical, `GI.CFSG.factors,
    `GI.Graph.Controller.clean_trace, `GI.RAM.Recovery.sweep_run,
    `GI.RAM.Recovery.Transcript.compile, `GI.RAM.Recovery.Paid.tabulateFin,
    `GI.RAM.Recovery.invoke_run, `GI.RAM.Recovery.query_word,
    `GI.RAM.Recovery.entry_word, `GI.Recovery.Gadget.read_index,
    `GI.Recovery.Gadget.numbered_degree, `GI.Recovery.listing_generates,
    `GI.Recovery.ExactTrials.generate, `GI.Recovery.absorb]
  for ax in ← collectAxioms root do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo "Checked CFSG, the installed service, both loops, projection, generation and charging."

#print axioms literal
#print axioms GI.single_exponential_full_joint_of_cfsg
#print axioms GI.Recovery.Service.joint
#print axioms GI.RAM.Recovery.Transcript.compile
#print axioms GI.RAM.Recovery.query_word
#print axioms GI.RAM.Recovery.entry_word
#print axioms GI.Recovery.listing_generates
#check GI.single_exponential_full_joint_of_cfsg

end GI.Verification.FullProgram
