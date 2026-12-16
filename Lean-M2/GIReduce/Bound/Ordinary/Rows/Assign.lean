import GIReduce.Bound.Ordinary.Rows.Image
import GIReduce.Bound.Ordinary.Perfect.Multiplicity
import GITheory.Bound.Rows.Width

/-!
# Computing the row of every simple position

The splitting of a perfect chief section provides an explicit
nonidentity marker of its simple type. Use that marker for all
coordinates and sift against the projected lists. The top of the
original frame acts on these rows, and each row has at most the
original local logarithm many positions.
-/

namespace GI.Faithful.Ordinary.Rows

open GI.Faithful.Layer GI.Simple GI.ChiefStep

attribute [local instance] GI.ChiefStep.section_normal

variable {d : ℕ} {j : Internal d} (F : Frame j) {B U : Slice j.base}
    (w : PerfectStep B U) (hu : U.group ≤ F.kernel) (v : w.context.Seed)

def assignment (hu : U.group ≤ F.kernel) : Faithful.Rows.Assignment v.split F.m where
  rows := F.imagePart (Frame.lower B w.above)
  commute := F.images_commute _
  full := F.lower_contains B w.above U hu
  member := F.lowerMember B w.above
  marker := ⟨v.v,v.inside⟩
  nontrivial h := v.nontrivial (congrArg (fun t : v.T => t.val) h)

abbrev owner (hu : U.group ≤ F.kernel) := (assignment F w v hu).slot

theorem owner_iff (i : v.Index) (r : Fin F.m) :
    owner F w v hu i = r ↔
      Faithful.Rows.component v.split i ≤ F.imagePart (Frame.lower B w.above) r :=
  (assignment F w v hu).slot_iff i r

theorem positions_le (r : Fin F.m) :
    ((assignment F w v hu).positions r).card ≤ F.maxLog :=
  ((assignment F w v hu).positions_bound r).trans
    (F.image_log (Frame.lower B w.above) r)

theorem moves_row (g : j.cover.group) (i k : v.Index)
    (h : Moves (conjugation v.split (B.cover.project g)) i k) :
    owner F w v hu k = F.slots g (owner F w v hu i) :=
  (assignment F w v hu).equivariant (B.cover.project g) h
    (F.lower_conjugate B w.above g _)

theorem equivariant (g : j.cover.group) (i : v.Index) :
    owner F w v hu (factorPerm (conjugation v.split (B.cover.project g)) i) =
      F.slots g (owner F w v hu i) :=
  moves_row F w hu v g i _ (moves_factorPerm _ _)

end GI.Faithful.Ordinary.Rows
