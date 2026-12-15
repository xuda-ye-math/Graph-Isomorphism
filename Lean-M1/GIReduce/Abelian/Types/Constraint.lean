import GIReduce.Abelian.Types.Independent
import GIReduce.Abelian.Types.Chart
import GIReduce.Abelian.Types.Intersection
import GIReduce.Vector.Affine.Assembly.Pull

/-!
# The single permutation constraint after the projected table

The source is the simultaneous group on the chart. The independent
coset carries actual synchronized lifts on the same permutation domain.
The correctness proof retains the old cover until the final pullback.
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

def constraint : Tables.Answer (GI.Faithful.Perm C.width) := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).allowed N.action (lookup N s hs hn A x y)
    (roster N s hs hn) t C.map

abbrev simultaneous := D.first N.action C.map

def original := N.image (simultaneous N s D C)

omit [DecidableEq P] in
theorem original_eq : (original N s D C).solutions =
    (↑(simultaneous N s D C).range : Set _) := by
  rw [original,N.image_eq,N.all_eq]
  ext w
  exact ⟨fun ⟨g,_,he⟩ => ⟨g,he⟩,fun ⟨g,he⟩ => ⟨g,Set.mem_univ g,he⟩⟩

theorem constraint_bound (n : ℕ) (ht : ∀ b, t = some b → b.generators.length ≤ n)
    (r : GeneratorCoset (GI.Faithful.Perm C.width))
    (hr : constraint N s hs hn A x y D u hu t C = some r) :
    r.generators.length ≤ n + (roster N s hs hn).length *
      (Nat.card P * Nat.card P + (m + Fintype.card P) * (Fintype.card P + m)) := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).allowed_bound N.action (lookup N s hs hn A x y)
    (roster N s hs hn) t C.map _ n (lookup_bound N s hs hn A x y) ht r hr

variable (h : ∀ a b, Correct N s hs hn A x y a b)
    (ht : answers t = (topInput N s hs hn A x y D h).solutions)

include ht in
theorem constraint_exact : simultaneous N s D C ⁻¹' answers (constraint N s hs hn A x y D u hu t C) =
    {g | N.action.act g x = y} := by
  let _ := labelType N s hs hn
  let _ := labelEq N s
  exact (recovery N s D u hu).exact N.action (lookup N s hs hn A x y) x y
    (roster N s hs hn) t C.map (lookup_exact N s hs hn A x y h) (roster_full N s hs hn)
    (ht.trans (top_solutions N s hs hn A x y D h)) C.kernel

include ht in
theorem intersection_eq : (original N s D C).solutions ∩
    answers (constraint N s hs hn A x y D u hu t C) =
      simultaneous N s D C '' {g | N.action.act g x = y} := by
  rw [original_eq,← constraint_exact N s hs hn A x y D u hu t C h ht]
  ext z
  constructor
  · rintro ⟨⟨g,rfl⟩,hg⟩
    exact ⟨g,hg,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,rfl⟩,hg⟩

end GI.Vector.Affine.Frame.Types
