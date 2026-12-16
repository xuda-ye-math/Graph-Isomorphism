import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Select
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Numbered

/-!
# The orbit image on the exact disjoint union

Choose one simple domain at the representative. The seed transporters
identify every other factor with it. The disjoint action has the same
kernel as the existing realization. Thus a paired lift computes the
permutation of each element of that very same image group.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful GI.Abelian.Realize GI.Tables.Label.Decode

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

attribute [local instance] image_decidable

def orbitDelta : Delta (w.Reference s O) :=
  Delta.compute (w.imageDomain _) _ (w.imageGenerators_eq (w.orbitRep s O))

theorem orbitDelta_natural {v : ℕ} (hv : 7 ≤ v) (e : w.Reference s O ≃* Alt v) :
    (w.orbitDelta s O).degree = v := (w.orbitDelta s O).natural_degree hv e

theorem orbitDelta_regular (h : ¬ Simple.NaturalAlternating (w.Reference s O)) :
    (w.orbitDelta s O).degree = Nat.card (w.Reference s O) :=
  (w.orbitDelta s O).regular_degree h

def deltaWidth := w.positionCount s O * (w.orbitDelta s O).degree

theorem deltaWidth_le : w.deltaWidth s O ≤ w.orbitWidth s O :=
  Nat.mul_le_mul_left _ ((w.orbitDelta s O).degree_le (w.orbitAlphabet s O))

theorem deltaWidth_bound {a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) :
    w.deltaWidth s O ≤ Nat.card (w.OrbitPosition s O) * (Scales.mk d).P ^ Simple.sparseExponent a 0 :=
  (w.deltaWidth_le s O).trans (w.orbitWidth_bound s O h)

theorem deltaWidth_natural {v : ℕ} (hv : 7 ≤ v) (e : w.Reference s O ≃* Alt v) :
    w.deltaWidth s O = Nat.card (w.OrbitPosition s O) * v := by
  rw [deltaWidth,w.positionCount_eq,w.orbitDelta_natural s O hv e]

theorem deltaWidth_regular (h : ¬ Simple.NaturalAlternating (w.Reference s O)) :
    w.deltaWidth s O = Nat.card (w.OrbitPosition s O) * Nat.card (w.Reference s O) := by
  rw [deltaWidth,w.positionCount_eq,w.orbitDelta_regular s O h]

def deltaPerm : w.OrbitStab s O →* Equiv.Perm (Fin (w.deltaWidth s O)) :=
  (Wreath.disjoint (w.positionRank s O) (w.orbitDelta s O).action).comp (w.orbitAut s O)

theorem deltaPerm_kernel : (w.deltaPerm s O).ker = (w.orbitPerm s O).ker :=
  (MonoidHom.ker_comp_of_injective _ _ (Wreath.disjoint_injective _ _
    (w.orbitDelta s O).positive (w.orbitDelta s O).faithful)).trans (w.orbitPerm_kernel s O).symm

theorem deltaPerm_affine (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.deltaPerm s O).ker = (w.orbitAffine s O).toPerm.ker :=
  (w.deltaPerm_kernel s O).trans (w.orbitPerm_affine s O hs hn)

def deltaDisplay : Rows.Display (w.OrbitStab s O)
    (Wreath.rowPerm (w.positionRank s O) (w.orbitAut s O)).ker :=
  Wreath.display (w.positionRank s O) (w.orbitDelta s O).action
    (w.orbitAut s O) (w.orbitDelta s O).positive

theorem deltaDisplay_points : (w.deltaDisplay s O).points.toPerm = w.deltaPerm s O :=
  RightAction.toPerm_ofPerm _

theorem deltaDisplay_fiber (i : Fin (w.positionCount s O)) :
    Nat.card ((w.deltaDisplay s O).Fiber i) = (w.orbitDelta s O).degree :=
  Wreath.display_fiber _ _ _ _ i

theorem deltaPerm_iff {g h : w.OrbitStab s O} :
    w.deltaPerm s O g = w.deltaPerm s O h ↔ w.orbitProject s O g = w.orbitProject s O h := by
  rw [(w.deltaPerm s O).eq_iff,(w.orbitProject s O).eq_iff,w.deltaPerm_kernel,
    orbitProject,MonoidHom.ker_rangeRestrict]

def deltaAction : w.OrbitPermImage s O →* Equiv.Perm (Fin (w.deltaWidth s O)) where
  toFun g := w.deltaPerm s O ((w.orbitLifts s O).pick g)
  map_one' := by
    rw [← (w.deltaPerm s O).map_one,w.deltaPerm_iff,w.orbitLifts_maps,map_one]
  map_mul' g h := by
    rw [← map_mul,w.deltaPerm_iff,w.orbitLifts_maps,map_mul,w.orbitLifts_maps,w.orbitLifts_maps]

theorem deltaAction_project (g : w.OrbitStab s O) :
    w.deltaAction s O (w.orbitProject s O g) = w.deltaPerm s O g :=
  (w.deltaPerm_iff s O).mpr (w.orbitLifts_maps s O _)

theorem deltaAction_injective : Function.Injective (w.deltaAction s O) := by
  intro x y he
  obtain ⟨g,rfl⟩ := w.orbitProject_onto s O x
  obtain ⟨h,rfl⟩ := w.orbitProject_onto s O y
  rw [w.deltaAction_project,w.deltaAction_project] at he
  exact (w.deltaPerm_iff s O).mp he

end GI.Vector.Affine.Job.Seed
