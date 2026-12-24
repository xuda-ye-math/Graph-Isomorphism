import Isomorphism.SingleExponential.Auxiliary.Layers.Filter

/-!
# The first comparison

The residue test returns immediately on full success or on a failed
rectangle. Its continuation only handles a proper comparison in which
every rectangle admits individual solutions.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

abbrev Residual (c : ℕ) := ∀ (s : Site) (_ : Displayed s.x) (t : s.Prepared) (r : t.Ready),
  t.Pending r (t.residuePart r) c (∀ x, t.equation.firstLevel r x)

namespace Residual

variable {c : ℕ} (a : Residual c) (S : SmallTable.Solver) (hc : 2 ≤ c)

def run (w : Site) (d : Displayed w.x) (t : w.Prepared) (r : t.Ready) :
    t.equation.BaseTest r (t.Decision r c) :=
  t.filter r (t.residuePart r) d (t.first_small r) S hc (t.residue_all r).mp (a w d t r)

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready},
    AtRecord f Γ w d t r → ∀ (e : ∀ i, ((t i).residuePart (r i)).q.goal ≠ Set.univ)
      (v : ∀ i, ((t i).residuePart (r i)).q.individual),
      Report f Γ w t r (P := fun i => ∀ x, (t i).equation.firstLevel (r i) x)
        (fun i => a (w i) (d i) (t i) (r i) (e i) (v i))

theorem report (runOK : a.Renders)
    {α : Type} {Γ : Context α} {f : Components.entries.Steps c} {w : α → Site}
    {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r) :
    Report f Γ w t r (fun i => a.run S hc (w i) (d i) (t i) (r i)) :=
  h.by_filter (fun i => (t i).residuePart (r i)) (fun i => (t i).first_small (r i))
    S hc h.residueView (fun i => ((t i).residue_all (r i)).mp)
    (fun i => a (w i) (d i) (t i) (r i)) (fun g => runOK (h.reindex g))

end Residual
end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
