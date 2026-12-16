import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Chief
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Ledger

/-!
# Independent checks of homogeneous vector transport

The degree, coordinate count, packet, and output clauses refer to the
same certified chief series. No slot data are assumed. The numerical
clause concerns the structural work recorded by the fourth-power engine.
-/

namespace GI.Verification.QuarticVectorAudit

open GI.Vector.Affine GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Ordinary.TopPrincipal.Fourth (fee)
open GI.Vector.Coordinates GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {d p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors)
    (hg : GammaHat d N.G)

include main hg in
theorem factors [Nontrivial N.V] (F : Type) [Field F] [Algebra N.powerBase.K F]
    (i : C.activeSlots) :
    2 ≤ C.refinement.dim (.inl i) ∧
    C.refinement.dim (.inl i) ^ 2 ≤ Nat.card (C.activeSeries.slotType i) ∧
    Nat.card (((Join.moving (π := C.activePerm) (C.refined F)).slotAction i).conjugation.left.range) ≤
      2 ^ (20282 * max 2 (Nat.clog 2 d.factorial)) :=
  ⟨(C.refinement_degree i).1,(C.refinement_degree i).2,C.refined_order F main hg i⟩

variable [DecidableEq P] (hd : 5 ≤ d) (x : N.VectorPair)

theorem coordinates :
    let E := (C.quarticTable hd main hg).engine
    (E.input x).rows ≤ N.action.weight ^ 4 ∧
    (E.input x).rows ^ 2 ≤ N.action.weight ^ 8 ∧
    (∀ i j b, (E.input x).cell i j = some b → b.generators.length ≤ Fintype.card P ^ 2) ∧
    (E.input x).solutions = {g | N.fourthAction.act g (N.power x.source) = N.power x.target} := by
  let T := C.quarticTable hd main hg
  refine ⟨T.rows,T.calls,?_,T.solutions x⟩
  intro i j b hb
  rw [sq,← Nat.card_eq_fintype_card]
  exact T.engine.short x i j b hb

theorem transport (a : N.Raw)
    (ha : (GeneratorCoset.interpret a).solutions = ((C.quarticTable hd main hg).engine.input x).solutions)
    (hs : ∀ b, a = some b → b.generators.length ≤ Fintype.card P ^ 2) :
    let r := finish C.simple x a
    (GeneratorCoset.interpret r).solutions = {g | N.action.act g x.source = x.target} ∧
    ∀ b, r = some b → b.generators.length ≤ Fintype.card P ^ 2 := by
  obtain ⟨he,hl⟩ := (C.quarticTable hd main hg).correct C.simple x a ⟨ha,hs⟩
  refine ⟨he,fun b hb => ?_⟩
  rw [sq,← Nat.card_eq_fintype_card]
  exact hl b hb

theorem price :
    ∃ a b : ℕ, ∀ {d p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
      {N : Frame.{0,0} p P d} (C : N.Chief) (hd : 5 ≤ d)
      (main : GI.CFSG.Factors) (hg : GammaHat d N.G)
      (x : N.VectorPair), N.Bounds n →
      let E := (C.quarticTable hd main hg).engine
      (E.input x).measure (N.available hg) ≤ ((n^4)^12)^14 ∧
      fee E x ≤ 2 ^ (a * d ^ 4) * n ^ b := by
  refine ⟨LocalTable.tablePrice.param,LocalTable.tablePrice.size,?_⟩
  intro d p n _ P _ _ N C hd main hg x hz
  let T := C.quarticTable hd main hg
  refine ⟨T.packet hz hg x,?_⟩
  rw [Nat.mul_comm _ (d^4),pow_mul]
  exact T.fee_le hz hd (N.action.weight_pos (N.commutant_field C.simple C.positive)) x

#print axioms factors
#print axioms coordinates
#print axioms transport
#print axioms price
#print axioms GI.Vector.Coordinates.Join.Quartic.coordinates_apply
#print axioms GI.Vector.Coordinates.ProjectiveImage.action_factor
#print axioms GI.Vector.Affine.Frame.Chief.quarticTable

end GI.Verification.QuarticVectorAudit
