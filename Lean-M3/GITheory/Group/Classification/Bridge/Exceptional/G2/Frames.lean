import GITheory.Group.Classification.Bridge.Exceptional.G2.Coordinates
import GITheory.Group.Height.Outer.Geck.Diagram.Commute
import GITheory.Group.Classification.Bridge.Geck.Roots

/-!
# Commuting frames in G₂

Conjugating the short root group by the long reflection gives a root
of coordinates (1,1). Reversing their roles gives (1,3). The signed
versions are strongly orthogonal, so all four pairs of root groups commute.
-/

noncomputable section
namespace GI.Simple.ExceptionalBridge.G2

open _root_.CFSG.Blueprint.Chevalley
open GeckBridge Geck Geck.Bruhat
open scoped Classical

def direction (i j : Fin 2) (s : Bool) : Roots .G2 :=
  (datum .G2).reflectionPerm (node .G2 i) (source (node .G2 j) s)

theorem direction_short (s : Bool) :
    (datum .G2).root (direction 0 1 s) = point (sign s) (sign s) := by
  erw [direction, root_reflect (τ := .G2)]
  cases s
  · erw [show source (node .G2 (1 : Fin 2)) false = node .G2 (1 : Fin 2) by rfl, root_node]
    erw [short_simple, reflect_long]
    rfl
  erw [show source (node .G2 (1 : Fin 2)) true =
    (datum .G2).reflectionPerm (node .G2 (1 : Fin 2)) (node .G2 (1 : Fin 2)) by rfl,
    root_opposite, root_node]
  erw [short_simple, neg_point, reflect_long]
  rfl

theorem direction_long (s : Bool) :
    (datum .G2).root (direction 1 0 s) = point (sign s) (3 * sign s) := by
  erw [direction, root_reflect (τ := .G2)]
  cases s
  · erw [show source (node .G2 (0 : Fin 2)) false = node .G2 (0 : Fin 2) by rfl, root_node]
    erw [long_simple, reflect_short]
    rfl
  erw [show source (node .G2 (0 : Fin 2)) true =
    (datum .G2).reflectionPerm (node .G2 (0 : Fin 2)) (node .G2 (0 : Fin 2)) by rfl,
    root_opposite, root_node]
  erw [long_simple, neg_point, reflect_short]
  rfl

def reflectedFrame (K : Type) [Field K] (i j : Fin 2) (s : Bool) :
    Frame (base .G2) K (direction i j s) :=
  ⟨node .G2 j, s, ⟨weyl (node .G2 i) 1, weyl_mem_monomial _ _⟩, by
    rw [weylHom_weyl]
    rfl⟩

theorem reflectedFrame_commute {K : Type} [Field K] (s t : Bool) (u v : K) :
    Commute ((reflectedFrame K 0 1 s).element u) ((reflectedFrame K 1 0 t).element v) := by
  apply frame_commute
  · rw [← isRoot_iff, direction_short, direction_long]
    exact no_sum s t
  rw [direction_short, direction_long]
  exact sum_ne_zero s t

end GI.Simple.ExceptionalBridge.G2
end
