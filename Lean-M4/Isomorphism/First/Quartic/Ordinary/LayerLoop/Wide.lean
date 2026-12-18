import GITheory.Bound.Enumeration.Scale
import Isomorphism.First.Quartic.Ordinary.LayerLoop.Source
import GITheory.Bound.Quartic.Scale

/-!
# Structural sources whose formulas use the enumeration work scale
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula

def NextWide (ok : Source → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Source}
    (pre rem : α → List (Bits × Bits)),
    (∀ i, ok (x i)) → (∀ i, pre i ++ rem i = (x i).log) →
    Num Γ (fun i => (x i).d) → Num Γ (fun i => (Scales.mk (x i).d).F) →
    Num Γ (fun i => GI.Enumeration.workScale (x i).d) →
    Word Γ (fun i => (x i).v) → Word Γ (fun i => tape (pre i)) →
    Word Γ (fun i => event (x i).answer (rem i))

def wideSize (x : Source) :=
  2+x.d+(Scales.mk x.d).F+GI.Enumeration.workScale x.d+x.v.length+x.log.length+(tape x.log).length

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
