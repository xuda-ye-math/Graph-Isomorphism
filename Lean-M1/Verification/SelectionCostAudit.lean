import GIReduce.Bound.Ordinary.Nonprincipal.Realize.SelectionCost
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaFee

/-!
# Costs of the natural chart on a single orbit

The independent estimate uses the original permutation degree and
coordinate width. It applies before enlarging the service size.
-/

namespace GI.Verification.SelectionCostAudit

open GI.Vector.Affine GI.FiniteAlgebra GI.Simple GI.Abelian.Realize

attribute [local instance] Job.Seed.image_decidable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem original (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    {n : ℕ} (hz : N.Bounds n) (ha : NaturalAlternating (w.Reference s O)) :
    let i := w.orbitRep s O
    2 * Job.Seed.smallChartFee (Fintype.card P) (w.imageGenerators i).length +
      2 * (w.positionCount s O * ((w.orbitDelta s O).degree ^ 5 * ((w.orbitGens s O).length + 1)))
      ≤ n^56 := by
  let i := w.orbitRep s O
  have hp := (w.positionCount_le s O).trans ((w.row_bound hs hn).trans N.dimension_le_width)
  have he := Delta.natural_width (w.imageDomain i) (w.orbitDelta s O) ha
  have hd : (w.orbitDelta s O).degree ≤ Fintype.card P + 8 :=
    he.trans (Nat.add_le_add (w.exposedFactor i).degree (by decide : 2 ≤ 8))
  have hg := Nat.add_le_add_right (w.orbitGens_length s O) 1
  have hu := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.pow_le_pow_left hd 5) hg))
  have hl : (w.imageGenerators i).length ≤ n^12 := by
    rw [Job.Seed.imageGenerators,Job.Seed.liftedGenerators,Transport.asMembers,List.length_map,
      List.length_map,List.length_attach]
    exact (w.factorGens_length i).trans ((Nat.pow_le_pow_left hz.degree 2).trans_eq
      (pow_mul _ 6 2).symm)
  refine le_trans ?_ (Delta.supplement_bound hz.large hz.degree hl hz.width)
  exact Nat.add_le_add_left hu _

#print axioms original
#print axioms Delta.natural_width
#print axioms Delta.screen_bound
#print axioms Delta.supplement_bound
#print axioms Delta.charged

end GI.Verification.SelectionCostAudit
