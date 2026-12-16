import GIReduce.Abelian.Types.Restore

/-!
# Finishing the principal vector transport

Use a single preliminary intersection on a chart and pull back to
the original cover. The assumptions below are local to the ordered
pairs, their one projected table, and the one optional intersection.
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

variable (R : Intersection C.width)

def finish := restore N (simultaneous N s D C) (constraint N s hs hn A x y D u hu t C) R

theorem finish_short (r : GeneratorCoset N.G)
    (hr : finish N s hs hn A x y D u hu t C R = some r) :
    r.generators.length ≤ Nat.card P * Nat.card P :=
  restore_short N _ _ R r hr

variable (h : ∀ a b, Correct N s hs hn A x y a b)
    (ht : answers t = (topInput N s hs hn A x y D h).solutions)

include ht in
theorem finish_exact
    (hR : ∀ b, constraint N s hs hn A x y D u hu t C = some b →
      answers (R (original N s D C) b) = (original N s D C).solutions ∩ b.solutions) :
    answers (finish N s hs hn A x y D u hu t C R) = {g | N.action.act g x = y} :=
  (restore_eq N (simultaneous N s D C) _ R hR).trans
    (constraint_exact N s hs hn A x y D u hu t C h ht)

include ht in
theorem finish_short_domain (E : Short.Engine) :
    answers (finish N s hs hn A x y D u hu t C (shortEngine E)) =
      {g | N.action.act g x = y} :=
  finish_exact N s hs hn A x y D u hu t C _ h ht (short_correct N _ _ E)

end GI.Vector.Affine.Frame.Types
