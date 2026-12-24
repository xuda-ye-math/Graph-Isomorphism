import Isomorphism.LogSquared.CoreRAM.Site

/-!
# Both recursive vector ports keep the original point list

Only the restricted module changes in the cell call. The probe
additionally replaces that module by the regular module.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.LogSquared.Wide
open GI.Quartic.Large.Linear.Jobs

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}


namespace Site
open GI.Faithful.Ordinary.Frame.Quartic
variable {I : Type} [Fintype I] [DecidableEq I] {A : Relative N u w v}
    (h : Site R e A) (main : GI.CFSG) (S : Split.System A.linear A.top.ker I)
    (many : 2 ≤ Fintype.card I) (o : I)

include h main many

theorem cell : Site R e (A.child S o) := by
  have step := A.child_edge S o main.factors main.outer_estimates (e := Track.weight d e) many
  exact ⟨h.distinct,A.blockFrame_bounds S o h.bounds,A.child_roots S o h.bounds,
    h.path.extend step⟩

theorem probe : Site R e (A.child S o).probeInput := by
  let B := A.child S o
  have step := A.child_probe_edge main.factors main.outer_estimates S o (a := Track.weight d e) many
  have hc := h.cell main S many o
  exact ⟨hc.distinct,B.probe_bounds hc.bounds hc.roots
    ((Nat.div_le_self _ _).trans (VectorEntry.dimension main A h.path)),
    A.child_probe_roots S o h.bounds,h.path.extend step⟩

end Site
end GI.LogSquared.CoreRAM
end
