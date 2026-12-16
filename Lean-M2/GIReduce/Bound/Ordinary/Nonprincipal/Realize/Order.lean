import GITheory.FPT.Classification
import GITheory.Abelian.Realize.Coordinate
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.PositionKernel

/-!
# Summed logarithmic order of the local images

Charge the position image and the kernel separately. The exact
multiplicity of equal-dimensional summands then yields the constant
sixteen for the full stabilizer images and for the top kernel images,
with every logarithm rounded up individually.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Bound.CurrentTop GI.Abelian.Realize GI.Abelian.Types

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem orbitPermImage_card :
    Nat.card (w.OrbitPermImage s O) = Nat.card (w.orbitAut s O).range := by
  obtain ⟨e⟩ := images_equiv _ _ (w.orbitPerm_kernel s O)
  exact Nat.card_congr e.toEquiv

theorem orbitConjugation_card :
    Nat.card (w.orbitConjugation s O).range = Nat.card (w.orbitAut s O).range := by
  obtain ⟨e⟩ := images_equiv _ _ (w.orbitAut_kernel s O)
  exact Nat.card_congr e.symm.toEquiv

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbitImage_card_le :
    Nat.card (w.OrbitImage s O) ≤ Nat.card (w.orbitAut s O).range := by
  obtain ⟨e⟩ := w.orbitImage_aut_equiv s O hs hn
  rw [Nat.card_congr e.toEquiv]
  have h : (w.kernelAut s O).range ≤ (w.orbitAut s O).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨w.orbit_inclusion s O g,rfl⟩
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

variable (models : GI.CFSG.Factors) (hd : 5 ≤ d) (hp : p ≤ d)

include models hd hp

theorem orbitAut_order :
    Nat.clog 2 (Nat.card (w.orbitAut s O).range) ≤
      16 * eta d * w.positionDimension * w.positionCount s O := by
  let f := w.positionImage s O
  have hc := GammaHat.of_surjective _ f.rangeRestrict_surjective (w.orbitAut_class s O)
  have ho := permutation_order _ hd hc
  rw [← w.positionCount_eq] at ho
  obtain ⟨b,hb,hk⟩ := coordinate_order models hd hp (w.positionDimension_pos hs hn)
    (w.embeds_image (w.orbitRep s O))
  have he : Nat.card f.ker ≤ (2^b)^w.positionCount s O := by
    rcases hk with ht|ht
    · exact (w.positionKernel_aut s O).trans (Nat.pow_le_pow_left ht _)
    exact (w.positionKernel_linear s O hs hn).trans (Nat.pow_le_pow_left ht _)
  apply Nat.clog_le_of_le_pow
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb) _)
  rw [pow_add,mul_pow]
  exact Nat.mul_le_mul (ho.trans (Nat.pow_le_pow_right
    (Nat.pow_pos (by decide)) (Nat.sub_le _ _))) he

theorem orbitAut_order_sum :
    ∑ D : w.Orbit s, Nat.clog 2 (Nat.card (w.orbitAut s D).range) ≤
      16 * eta d * N.dimension := by
  let O := w.orbitOf s (w.label 1)
  have hx : 0 < (w.orbitLayer s).count := Nat.zero_lt_of_lt O.isLt
  have hc (D : w.Orbit s) : w.positionCount s D = w.positionCount s O :=
    Nat.eq_of_mul_eq_mul_left hx
      ((w.orbit_position_count s D).trans (w.orbit_position_count s O).symm)
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    fun D _ => w.orbitAut_order s D hs hn models hd hp)
  simp_rw [hc]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← w.orbitPositionDimension_mul s O hs hn]
  change Fintype.card (Fin (w.orbitLayer s).count) * _ ≤ _
  rw [Fintype.card_fin]
  exact le_of_eq (by ac_rfl)

theorem orbitPermImage_order_sum :
    ∑ D : w.Orbit s, Nat.clog 2 (Nat.card (w.OrbitPermImage s D)) ≤
      16 * eta d * N.dimension := by
  simp_rw [w.orbitPermImage_card]
  exact w.orbitAut_order_sum s hs hn models hd hp

theorem orbitImage_order_sum :
    ∑ D : w.Orbit s, Nat.clog 2 (Nat.card (w.OrbitImage s D)) ≤
      16 * eta d * N.dimension :=
  (Finset.sum_le_sum (fun D _ => Nat.clog_mono_right 2
    (w.orbitImage_card_le s D hs hn))).trans (w.orbitAut_order_sum s hs hn models hd hp)

end GI.Vector.Affine.Job.Seed
