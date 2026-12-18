import Isomorphism.SingleExponential.Affine.Install
import Isomorphism.SingleExponential.Auxiliary.Double.Physical
import Lean.Util.CollectAxioms

/-!
# From displayed two-correction instructions to both graph interfaces

Fix the actual order of the faithful letters, the full forest charge,
the two-correction payload and the starting tree. No order bound on the
ambient group is supplied. The remaining hypotheses are listed explicitly.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialDouble

open GI.Auxiliary.SingleExponential.Recursion
open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential.Adaptive
open GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large (Solvers Entry)
open GI.SingleExponential

variable {P : Type 1} (a : Double.OrbitEntry P) {b c : ℕ}
    (f : a.Steps c)
    (preserve : (a.contract f).Preserves a.space)
    (bound : ∀ p, (a.payload p).length ≤ volume (a.pending p) (a.env p) ^ b)
    (restrict : Adaptive.Restrictor (a.encoding f))

include preserve bound restrict in
private theorem auxiliary : Physical (Double.reduction (a.solve f)) :=
  Double.Realizes.physical (a.realizes f preserve bound restrict)

include preserve bound restrict in
private theorem graph {k : ℕ} {r : Rules} (h : CFSG) (hk : 42 ≤ k)
    (A : Solvers r) (Q : Entry.Replay k A) (ha : ∀ d hd, (A d hd).Correct)
    (work : ∀ d hd, SingleExponential.Exact.Priced (A d hd)) :
    UniformSingleExponentialGI :=
  of_ordinary_auxiliary h.factors _ (auxiliary a f preserve bound restrict)
    hk A Q ha work

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``auxiliary, ``graph, ``Double.Job.data_size, ``Double.Realizes.physical,
      ``Double.OrbitEntry.realizes, ``Double.OrbitEntry.original, ``Double.OrbitEntry.initial_list,
      ``Double.OrbitEntry.child, ``Double.OrbitEntry.drop, ``Double.OrbitEntry.storage,
      ``Double.OrbitEntry.inspector, ``TreeWire.initial, ``TreeWire.size, ``DomainWire.size] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms auxiliary
#print axioms graph

end GI.Verification.SingleExponentialDouble
