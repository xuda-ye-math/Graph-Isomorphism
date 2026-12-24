import Isomorphism.SingleExponential.Chief.Install
import Isomorphism.SingleExponential.Auxiliary.Cells
import Isomorphism.SingleExponential.Chief.Mixed.Reply
import Lean.Util.CollectAxioms

/-!
# From a physical auxiliary service to the original mixed reply

The two sides of the composition use the same solver. The conclusion fixes
the supplied numbering and the actual answer including the kernel. The
physical service and the uniform bounds on the input are still hypotheses.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential.Audit

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential EvaluationRAM GI.Faithful
open GI.Quartic.Large.Linear.Jobs.ChartRAM

private theorem mixedReply {aux : Solver} (hp : Physical aux)
    {α : Type} {Γ : Context α} {x : α → EvaluationRAM.Cell} {s : α → Scales}
    {m : α → ℕ} (u : ∀ i, (x i).N.G →* Perm (m i))
    (view : ∀ i, Descent.View (x i).N (u i))
    (hm : Num Γ m) (h : Feed Γ x) (r : Roster Γ x) (p : Prices Γ x s)
    (gen : PermList Γ (fun i => (x i).D.gens.map ((x i).sourceAct (u i)))) :
    Word Γ (fun i => Pullback.reply ((x i).sourceAct (u i)) (test aux (p.valid i)).answer) :=
  reply aux u view (cells_of_physical hp) hm h r p gen

-- Each occurrence is charged, even for equal children.
example (a : Job) : a.children.length + (a.children.map Job.work).sum ≤ a.work :=
  a.pays

example (a : Job) (i j : a.Index) :
    (a.calls i j).map Job.record = (a.panel i j).journal := a.journal i j

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``mixedReply, ``Job.pays, ``Job.journal, ``SingleExponential.small, ``Job.panel_output,
      ``Prices.answer, ``root_cost, ``test_word, ``cells_of_physical, ``reply] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms mixedReply

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential.Audit

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential.Audit

open Formula Image GI.Faithful GI.RAM.Auxiliary.SingleExponential GI.Vector.Affine
open GI.Vector.Homogeneous GI.Quartic.OrdinaryRAM.Regular.Layers

-- Both tests use the installed cells. Only the visible quotient of a
-- projected channel has the group-class bound.
private theorem projected {aux : Solver} (u : Physical aux) {α : Type} {Γ : Context α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} (w : Shown Γ z)
    (x : ∀ i, (z i).Projection) :
    letI := Frame.Chief.shortCells aux
    (∀ i, (x i).channel.sound) →
      GI.Quartic.TableRAM.Lifted.Ports Γ (fun i => (x i).channel) →
      Plays Γ (fun i => (x i).log) (fun i => (x i).answer) ∧
      ∀ i, (z i).y.Good ((x i).query.run (x i).service.f) ∧
        Query.Within (fun a => a.val.measure (Relative.presentation (z i).M))
          (x i).service.f (x i).query
          (GI.SingleExponential.limits Point.Projection.prices (d i) (x i).n) := by
  let := Frame.Chief.shortCells aux
  intro sound ports
  exact ⟨w.projected_of_physical u x sound ports, fun i => ⟨(x i).correct (sound i),
    (x i).priced⟩⟩

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``projected, ``renders_of_physical, ``Shown.direct_of_physical,
      ``Shown.relative_of_physical, ``Point.fee, ``Point.Projection.log_eq] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms projected

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential.Audit
