import GITheory.FPT.Factors
import GITheory.Group.Classification.Bridge.Classical.Native
import GITheory.Group.Classification.Bridge.Suzuki
import GITheory.Group.Classification.Bridge.Exceptional.Schreier
import GITheory.Group.Classification.Bridge.Exceptional.GeckCatalog
import GITheory.Group.Classification.Bridge.Exceptional.AmbientRee
import GITheory.Group.Classification.Bridge.Geck.Twist
import GITheory.Group.Classification.Bridge.Exceptional.G2.Fixed
import GITheory.Group.Classification.Bridge.ReeF4.Large
import CFSG.Blueprint.Catalog

/-!
# The classification catalogue and the simple-factor estimates

The classical, Suzuki and Chevalley comparisons are local theorems.
For the two Ree families, a nontrivial rank-one map in the original
fixed group suffices. The ambient spaces have dimension at most 52,
which also bounds the Tits case over the field with two elements.
No group order formula is needed for these three cases.
-/

namespace GI.CFSG

open Simple Simple.GeckBridge Simple.ExceptionalBridge
open _root_.CFSG.Blueprint

/-- The three statements supplied by the classification library suffice.
Both maps from SL₂ into the Ree fixed groups are constructed locally. -/
theorem factors_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : CatalogSchreier) : Factors := by
  intro T _ _ _ _
  rcases exhaustive T with hp | ha | hc | he | ⟨s, ⟨e⟩⟩
  · exact (SmallBridge.no_cyclic hp).elim
  · exact Or.inl ((SmallBridge.of_alternating ha).imp_right (Or.imp_right Or.inl))
  · exact Or.inl (Or.inr (Or.inl (ClassicalBridge.of_classicalRep hc)))
  · refine Or.inl (Or.inr (Or.inr ?_))
    rcases he with ⟨t, p, f, -, hm⟩ | ⟨t, p, f, ht, hm⟩ | ⟨p, f, hm⟩
    · have h := of_chevalley equiv diagram intertwine hm
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr ⟨reeTits_of_roots smallReeRoot largeReeRoot hm, low_of_reeTits schreier ht hm⟩
    · exact Or.inl (Or.inr (Or.inl (SuzukiBridge.coverage hm)))
  · obtain ⟨σ⟩ := sporadic s
    exact Or.inr ⟨s, ⟨e.trans σ⟩⟩

end GI.CFSG
