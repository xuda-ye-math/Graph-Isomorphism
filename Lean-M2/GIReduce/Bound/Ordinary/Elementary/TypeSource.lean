import GIReduce.Bound.Ordinary.Elementary.PresentedSource
import GIReduce.Bound.Ordinary.Elementary.SectionSource
import GIReduce.Abelian.Types.RegularFrame
import GITheory.Abelian.Types.RegularEmbedding

/-!
# Sources for the principal component and denominator calls

A homogeneous component uses a submodule of the old action. Evaluation
embeds the regular image algebra in at most the original dimension
many copies of that component. This keeps the permutation source
degree polynomial for the auxiliary denominator computation as well.
-/

noncomputable section

namespace GI.Vector.Source.Presented

open GI.Abelian.Types GI.Vector.Affine GI.Vector.Affine.Frame.Types
open GI.FiniteAlgebra.Solvable

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (S : Presented N.action n) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension) (a : Labels N s)

def compare [DecidableEq P] :
    Presented (frame N s hs hn a).action n :=
  S.sub _ (stabilizer a).subtype (part a).subtype (part a).subtype_injective
    (fun _ _ => rfl)

def onComponent : Presented (component a) n :=
  S.sub _ (listGroup s).subtype (part a).subtype (part a).subtype_injective
    (fun _ _ => rfl)

def probe : Presented (regularFrame N s a).action (n * N.dimension) := by
  let v := Regular.embedding a (semisimple_normal hs _)
  let e := Classical.choose v
  have hi := (Classical.choose_spec v).1
  have he := (Classical.choose_spec v).2
  apply ((S.onComponent s a).embedded (Regular.lifted (component a)) e hi he).enlarge
  rw [Nat.card_fin]
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (count_pos N s hs hn)).trans
    (row_mass N s hs hn a))

def restrict (L : N.Restriction) : Presented L.child.action n :=
  S.quotient _ L.embed L.project L.onto L.equivariant

end GI.Vector.Source.Presented

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Source
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U] (q : Task B U k)

def presented : Presented q.leaf.frame.action j.degree where
  H := j.cover.group
  X := Fin j.degree
  π := j.base.domain.ρ.toPerm
  faithful := j.base.domain.faithful
  degree := (Nat.card_fin _).le
  origin := q.origin

end GI.Faithful.Ordinary.Elementary.Task
