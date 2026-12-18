import Isomorphism.SingleExponential.Ordinary.Radical.Bound
import Isomorphism.SingleExponential.Ordinary.Alphabet.Support
import Isomorphism.First.Quartic.Projection.Inflation.Affine.Choice
import Lean.Util.CollectAxioms

/-!
# The two ordinary orbit cutoffs

The orbit bound applies to the selected marker. Check both the normal
closure and the precise generator list used by the radical loop. For
the natural alphabet compare the number of samples with its own size.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialOrdinary

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous.Split
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit
open GI.RAM.QuarticProjection.Inflation.Affine (automorphism)
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)

example (x : Catalogue) : x.samples.length ≤ x.alpha.points.length ^ 3 :=
  x.samples_bound

example (u : Section) :
    Atoms.hull (u.π u.adjusted.a) = Atoms.hull (u.π u.a) :=
  (u.frame.input.valid u.simple u.perfect).2

-- Every projected table is in the input numbering. There is no extra
-- assumption on the order of the group or the length of the old orbit.
private theorem originalList (h : CFSG) {α : Type} {Γ : Context α} (u : α → Section)
    (hv : Visible Γ (fun i => (u i).frame)) (hd : ∀ i, 5 ≤ (u i).d)
    (hw : Num Γ (fun i => 2 ^ (u i).d))
    (l : ∀ i, List (u i).v.G) (hl : PermList Γ (fun i => (l i).map (u i).v.act)) :
    PermList Γ (fun i => (Atoms.centralize (u i).v.D (u i).π (u i).onto (u i).s (u i).full
      (u i).t (u i).ker (u i).a (u i).simple (u i).perfect (u i).bounded (l i)).map
      (u i).v.act) :=
  hv.singleExponential (fun i => (automorphism h.factors (u i).d).order) hd hw l hl

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``originalList, ``Atoms.centralize_eq, ``Atoms.Slice.valid,
      ``Section.adjusted_bound, ``Section.rows_eq, ``Visible.singleExponential,
      ``Catalogue.samples_bound, ``Catalogue.sample_test, ``Catalogue.Display.transport] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms originalList

end GI.Verification.SingleExponentialOrdinary
