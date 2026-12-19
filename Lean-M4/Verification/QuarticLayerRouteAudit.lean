import Isomorphism.First.Quartic.Ordinary.LayerRoute.Result

/-!
# The ordinary leaf interface

The main interface permits a validity hypothesis on earlier replies.
A stronger check here omits that hypothesis. Only the decomposition
of the chronological question list and the unused suffix are needed.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticLayerRoute

open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.Inflation.Affine.Probe (computes)
open GI.RAM.First.Quartic.Inflation.Affine.TopOnly (tests pulls)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

theorem branches (k : ℕ) : Replay k := replay k

theorem unchecked {α : Type} {Γ : Formula.Context α} {k : ℕ}
    (v : α → Site) (q : ∀ a, Leaf (v a) k)
    (l : ∀ a, Trace (v a) k) (hv : Visible Γ v)
    (hq : Word Γ (fun a => First.Quartic.Inflation.Affine.packet
      (Jobs.cover (q a).frame) (q a).job))
    (he : ∀ a, (q a).frame.points = (v a).e.frame.points)
    (hl : ∀ a, (l a).follows (q a)) (hw : Word Γ (fun a => (l a).input)) :
    Word Γ (fun a => (l a).output (q a)) :=
  run pulls (prepare (q := q) computes tests hv hq he) l hl hw

#print axioms screen
#print axioms tops
#print axioms immediate
#print axioms restricted
#print axioms active
#print axioms consume
#print axioms branches
#print axioms unchecked

end GI.Verify.QuarticLayerRoute
