import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adjust
import GIReduce.Vector.Affine.Entries.Orbit

/-!
# Search on annihilator classes

An orbit point carries only a vector representative. Equality is
tested on the computed rows of its two annihilators. The action and
the test descend to classes, so no list of all vectors is needed.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

def Line (N : Frame.{0,0} p P d) := Quotient (Setoid.ker N.action.annihilator)

def point (N : Frame.{0,0} p P d) (v : N.V) : Line N :=
  Quotient.mk (Setoid.ker N.action.annihilator) v

theorem point_eq (v w : N.V) :
    point N v = point N w ↔ N.action.annihilator v = N.action.annihilator w :=
  Quotient.eq

instance lineEq (N : Frame.{0,0} p P d) : DecidableEq (Line N) :=
  fun x y => Quotient.recOnSubsingleton₂ x y fun v w =>
    decidable_of_iff (equalRows N v w) ((equalRows_iff v w).trans (point_eq v w).symm)

def move (N : Frame.{0,0} p P d) (x : Line N) (g : N.G) : Line N :=
  Quotient.liftOn x (fun v => point N (N.action.act g v)) fun a b hab => by
    rw [point_eq,← N.action.move_annihilator,← N.action.move_annihilator]
    exact congrArg (fun z => N.action.adjoint.subspaces.act z g) hab

def action (N : Frame.{0,0} p P d) : RightAction N.G (Line N) where
  act := move N
  act_one x := by
    refine Quotient.inductionOn x ?_
    intro v
    exact congrArg (point N) (N.action.act_one v)
  act_mul x g h := by
    refine Quotient.inductionOn x ?_
    intro v
    exact congrArg (point N) (N.action.act_mul g h v)

theorem moved (v : N.V) (g : N.G) :
    (action N).act (point N v) g = point N (N.action.act g v) := rfl

theorem matches_iff (v w : N.V) (g : N.G) :
    (action N).act (point N v) g = point N w ↔ g ∈ N.projectiveSet v w := by
  rw [moved,point_eq,N.projective_mem]

def scan (N : Frame.{0,0} p P d) (v : N.V) (cap : ℕ) : Option (List N.G) :=
  Bounded.representatives (action N) (point N v) N.gens cap

end GI.Vector.Affine.Frame.Projected
