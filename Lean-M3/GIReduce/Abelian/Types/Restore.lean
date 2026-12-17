import GIReduce.Abelian.Types.Constraint

/-!
# The preliminary call and the final pullback

The service contract is used at most once and only on the actual pair
of cosets. An empty independent coset causes no intersection request.
The final generator bound holds even on arbitrary service replies.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.Faithful GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

abbrev Intersection (m : ℕ) :=
  GeneratorCoset (Perm m) → GeneratorCoset (Perm m) → Tables.Answer (Perm m)

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (f : N.G →* Perm m) (c : Tables.Answer (Perm m))
    (R : Intersection m)

def Requested : Prop :=
  ∀ b, c = some b → answers (R (N.image f) b) = (N.image f).solutions ∩ b.solutions

def restore : Tables.Answer N.G :=
  let a := c.bind (R (N.image f))
  let z := (N.lifts f).pullAnswer 1 a
  ((Result.leaf (extra := 0) z rfl).shorten N.π N.points N.faithful N.full).answer

theorem restore_short (r : GeneratorCoset N.G) (hr : restore N f c R = some r) :
    r.generators.length ≤ Nat.card P * Nat.card P :=
  (Result.leaf (extra := 0) ((N.lifts f).pullAnswer 1 (c.bind (R (N.image f)))) rfl).short
    N.π N.points N.faithful N.full hr

theorem restore_eq (hR : Requested N f c R) : answers (restore N f c R) = f ⁻¹' answers c := by
  let a := c.bind (R (N.image f))
  let z := (N.lifts f).pullAnswer 1 a
  refine ((Result.leaf (extra := 0) z rfl).shorten N.π N.points N.faithful N.full).correct.trans ?_
  have he : answers a = (f '' N.all.solutions) ∩ answers c := by
    rw [← N.image_eq]
    cases c with
    | none => exact (Set.inter_empty _).symm
    | some b => exact hR b rfl
  have hs := (N.lifts f).pullAnswer_exact 1 a (he.le.trans Set.inter_subset_left)
  change answers z = N.all.solutions ∩ f ⁻¹' answers a at hs
  rw [hs,he,N.all_eq,Set.univ_inter]
  ext g
  exact ⟨fun h => h.2,fun h => ⟨⟨g,Set.mem_univ _,rfl⟩,h⟩⟩

def shortEngine (E : Short.Engine) : Intersection m := fun u v => (Short.run u v E).1

omit [DecidableEq P] in
theorem short_correct (E : Short.Engine) : Requested N f c (shortEngine E) :=
  fun b _ => Short.exact _ b E

end GI.Vector.Affine.Frame.Types
