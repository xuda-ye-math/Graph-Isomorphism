import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaAction
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Bounds

/-!
# The exact permutation presentation of the same affine problem

Compress once on the exact domain. The image group, module, cocycle
and target remain unchanged. Since the degree only decreases, every
good reply can be restored by the original full-kernel procedure.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful GI.Simple

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

def deltaDomain : GI.Service.Domain (w.OrbitPermImage s O) (Fin (w.deltaWidth s O)) where
  ρ := RightAction.ofPerm (w.deltaAction s O)
  faithful := by rw [RightAction.toPerm_ofPerm]; exact w.deltaAction_injective s O
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def deltaNumbered : Numbered d (w.deltaWidth s O) (w.OrbitPermImage s O) where
  action := w.deltaAction s O
  injective := w.deltaAction_injective s O
  gens := (w.deltaDomain s O).reduce (w.orbitNumbered s O).gens
  generated := by rw [GI.Service.Domain.reduce_eq,(w.orbitNumbered s O).generated]
  classBound := w.orbitPermImage_class s O

theorem deltaNumbered_short : (w.deltaNumbered s O).gens.length ≤ w.deltaWidth s O ^ 2 := by
  dsimp only [deltaNumbered]
  exact ((w.deltaDomain s O).reduce_bound (w.orbitNumbered s O).gens).trans_eq
    (congrArg (· ^ 2) (Fintype.card_fin (w.deltaWidth s O)))

theorem deltaNumbered_le : (w.deltaNumbered s O).gens.length ≤ (w.orbitNumbered s O).gens.length := by
  dsimp only [deltaNumbered,GI.Service.Domain.reduce]
  exact (compressWith_sublist (w.deltaDomain s O).member (w.orbitNumbered s O).gens).length_le

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def deltaFrame : Frame.{0,0} p (Fin (w.deltaWidth s O)) d where
  G := (w.orbitFrame s O hs hn).G
  V := (w.orbitFrame s O hs hn).V
  π := (w.deltaDomain s O).ρ
  faithful := (w.deltaDomain s O).faithful
  points := List.finRange _
  full := List.mem_finRange
  gens := (w.deltaNumbered s O).gens
  generated := (w.deltaNumbered s O).generated
  action := (w.orbitFrame s O hs hn).action
  coords := (w.orbitFrame s O hs hn).coords
  bounded := (w.orbitFrame s O hs hn).bounded

def deltaJob (D : w.Orbit s) : Job (w.deltaFrame s O hs hn) where
  f := (w.orbitJob s O hs hn D).f
  cocycle := (w.orbitJob s O hs hn D).cocycle
  target := (w.orbitJob s O hs hn D).target

theorem deltaJob_exact (D : w.Orbit s) :
    (w.orbitProject s O) ⁻¹' (w.deltaJob s O hs hn D).solutions = w.orbitHits s O D :=
  w.orbitJob_exact s O hs hn D

theorem deltaJob_good (D : w.Orbit s) {r : (w.deltaFrame s O hs hn).Raw}
    (hr : (w.deltaJob s O hs hn D).Good r) : (w.orbitJob s O hs hn D).Good r := by
  refine ⟨hr.1,fun b hb => (hr.2 b hb).trans ?_⟩
  rw [Nat.card_fin,Nat.card_fin]
  exact Nat.mul_le_mul (w.deltaWidth_le s O) (w.deltaWidth_le s O)

theorem deltaFrame_class : GammaHat d (w.deltaFrame s O hs hn).G :=
  w.orbitPermImage_class s O

theorem deltaFrame_simple : (w.deltaFrame s O hs hn).action.Simple :=
  w.orbitFrame_simple s O hs hn

theorem deltaJob_nonprincipal (D : w.Orbit s) :
    ¬ Principal (w.deltaFrame s O hs hn).action (w.deltaJob s O hs hn D).f :=
  w.orbitJob_nonprincipal s O hs hn D

theorem deltaFrame_faithful : Function.Injective (w.deltaFrame s O hs hn).action.left :=
  w.orbitFrame_faithful s O hs hn

theorem deltaFrame_bounds {a n : ℕ} (h : ExceptionalOrder.{0} d a) (hz : N.Bounds n) :
    (w.deltaFrame s O hs hn).Bounds (orbitScale d a * n) := by
  have u := w.orbitFrame_bounds s O hs hn h hz
  have hd := u.degree
  rw [Fintype.card_fin] at hd
  have hw := (w.deltaWidth_le s O).trans hd
  refine ⟨u.large,u.characteristic,?_,?_,?_,?_⟩
  · rw [Fintype.card_fin]
    exact hw
  · exact u.width
  · change (List.finRange (w.deltaWidth s O)).length ≤ _
    rw [List.length_finRange]
    exact hw
  dsimp only [deltaFrame]
  exact (w.deltaNumbered_short s O).trans
    ((Nat.pow_le_pow_left hw 2).trans_eq (pow_mul _ 6 2).symm)

theorem deltaDegree {a m : ℕ} (h : ExceptionalOrder.{0} d a) (hm : w.positionCount s O ≤ m) :
    Fintype.card (Fin (w.deltaWidth s O)) ≤ m * orbitScale d a := by
  have hd := w.orbitDegree s O h hm
  rw [Fintype.card_fin] at hd ⊢
  exact (w.deltaWidth_le s O).trans hd

end GI.Vector.Affine.Job.Seed
