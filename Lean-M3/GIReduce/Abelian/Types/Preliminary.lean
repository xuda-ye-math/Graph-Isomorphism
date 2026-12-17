import GIReduce.Abelian.Types.Finish
import GITheory.Abelian.Types.Preliminary

/-!
# Structural data behind the actual preliminary pair

A nonempty right answer supplies a lift of its representative to the
synchronized group. The two computed cosets have the required forms
with respect to the denoted top and its independent coordinates.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (A : Service N s hs hn) (x y : N.V)

variable {Q : Type} [Group Q] (D : Projection (listGroup s) Q)

variable {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

variable (t : Tables.Answer Q) (C : D.Chart N.action)

open GI.Abelian.Preliminary

variable (h : ∀ a b, Correct N s hs hn A x y a b)
    (ht : answers t = (topInput N s hs hn A x y D h).solutions)

include ht in
theorem right_coset (b : GeneratorCoset (GI.Faithful.Perm C.width))
    (hb : constraint N s hs hn A x y D u hu t C = some b) :
    let _ := labelType N s hs hn
    ∃ w : D.synchronized N.action, C.map w = b.rep ∧
      D.denote N.action w ∈ D.seek N.action x y ∧
      b.solutions = C.map '' (D.denote N.action ⁻¹'
        RightSet (D.source N.action x) (D.denote N.action w)) := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  have he : answers (constraint N s hs hn A x y D u hu t C) =
      D.second N.action C.map x y :=
    (recovery N s D u hu).allowed_eq N.action (lookup N s hs hn A x y) x y
      (roster N s hs hn) t C.map (lookup_exact N s hs hn A x y h) (roster_full N s hs hn)
      (ht.trans (top_solutions N s hs hn A x y D h))
  rw [hb] at he
  change b.solutions = _ at he
  obtain ⟨w,hw,hb'⟩ := he.le (mem_rightSet_self _ _)
  exact ⟨w,hb',hw,he.trans (D.presented_second N.action C.map hw)⟩

include ht in
theorem preliminary (b : GeneratorCoset (GI.Faithful.Perm C.width))
    (hb : constraint N s hs hn A x y D u hu t C = some b) :
    let _ := labelType N s hs hn
    let f := D.together N.action
    let q := D.denote N.action
    let π := D.top N.action
    let e := D.kernelProduct N.action
    Function.Surjective q ∧ Function.Surjective π ∧ C.map.ker ≤ q.ker ∧
    Covers π e (q.comp f).range ∧ Independent π e (D.source N.action x) ∧
    (original N s D C).solutions = (↑(C.map.comp f).range : Set _) ∧
    ∃ z, z ∈ D.seek N.action x y ∧
      b.solutions = C.map '' (q ⁻¹' RightSet (D.source N.action x) z) := by
  let _ := labelType N s hs hn
  obtain ⟨w,_,hw,he⟩ := right_coset N s hs hn A x y D u hu t C h ht b hb
  exact ⟨D.denote_onto N.action,D.top_onto N.action,C.kernel,D.first_covers N.action,
    D.independent N.action x,original_eq N s D C,_,hw,he⟩

end GI.Vector.Affine.Frame.Types
