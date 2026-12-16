import CFSGIntegration.Smoke
import CFSG.LocalAnalysis.ComponentInitial.KProperPumpUpStatement

/-!
# Optional comparison with the native Schreier definitions

The light test uses only the catalogue imports. This test also imports the
upstream statement of Schreier and compares its definitions by reduction.
Neither test imports the three classification proofs.
-/

namespace GI.CatalogueSmoke

open _root_.CFSG.Blueprint

example (G : Type) [Group G] :
    _root_.CFSG.ComponentClassification.OuterAutomorphisms.inner G = inner G := rfl

example (G : Type) [Group G] :
    _root_.CFSG.ComponentClassification.OuterAutomorphisms.Outer G = Outer G := rfl

example : _root_.CFSG.LocalAnalysis.ComponentInitial.SchreierFor Catalog =
    SchreierFor Catalog := rfl

end GI.CatalogueSmoke
