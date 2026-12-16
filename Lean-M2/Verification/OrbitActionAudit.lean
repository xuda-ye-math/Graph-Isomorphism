import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Specialize
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Mass
import Isomorphism.Frames

/-!
# Independent checks on a nonprincipal orbit equation

The action is on disjoint alphabets. The stabilizer maps to an
image with the same affine and linear kernels. For the complete
matrix the supplied classified table procedure asks only ordinary
short intersections. All cost and length conclusions allow arbitrary
replies, including replies which violate the intersection predicate.
-/

noncomputable section

namespace GI.Verification.OrbitActionAudit

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport Subgroup

section Generic

attribute [local instance] Job.Seed.image_decidable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

theorem disjoint (g : w.OrbitStab s O) (i : w.OrbitPosition s O)
    (b : Fin (w.orbitSize s O)) :
    let e := Wreath.blockLetters (w.positionRank s O) (w.orbitSize s O)
    let y := w.orbitAut s O g
    (w.orbitPerm s O g)⁻¹ (e (i,b)) =
      e (y.outer⁻¹ i,((w.orbitAlphabet s O).perm (y.base i))⁻¹ b) :=
  Wreath.disjoint_apply _ _ _ _ _

include hs hn in
theorem kernels :
    Function.Injective (w.orbitEncode s O) ∧
    (w.orbitPerm s O).ker = (w.orbitConjugation s O).ker ∧
    (w.orbitPerm s O).ker = (w.orbitAffine s O).toPerm.ker ∧
    (w.orbitPerm s O).ker = ((w.orbitSystem s).localLinear O).left.ker ∧
    (∀ g : w.OrbitStab s O, w.orbitPerm s O g = 1 ↔
      ∀ j : w.OrbitPosition s O, w.q g.val ∈ centralizer (w.image j.val : Set _)) := by
  refine ⟨w.orbitEncode_injective s O,w.orbitPerm_conjugation s O,w.orbitPerm_affine s O hs hn,
    w.orbitPerm_linear s O hs hn,fun g => ?_⟩
  rw [← MonoidHom.mem_ker,w.orbitPerm_kernel,MonoidHom.mem_ker,w.orbitAut_iff,w.orbit_central]

theorem inner (hu : w.U.map N.action.left.rangeRestrict ≤
    (listGroup s).map N.action.left.rangeRestrict) :
    Function.Injective (w.independentInner s O) ∧
    (∀ z : w.OrbitPosition s O → w.Reference s O, ∃ g : listGroup s,
      w.orbitAut s O (w.orbit_inclusion s O g) = w.independentInner s O z) ∧
    (∀ i j : w.OrbitPosition s O, ∃ g : w.OrbitStab s O,
      g.val ∈ listGroup s ∧ (w.positionAction s O).act i g = j) ∧
    Nat.card (w.Reference s O) ^ w.positionCount s O ≤ Nat.card (w.kernelAut s O).range :=
  ⟨w.independentInner_injective s O,w.independentInner_inside s O hu,
    w.positions_transitive s O,w.kernelAut_lower s O hu⟩

theorem domain {a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) :
    0 < w.positionCount s O ∧ 0 < w.orbitSize s O ∧
    w.orbitSize s O ≤ (Scales.mk d).P ^ (33 + a) ∧
    w.orbitWidth s O = Nat.card (w.OrbitPosition s O) * w.orbitSize s O ∧
    (∀ i : Fin (w.positionCount s O), Nat.card ((w.orbitDisplay s O).Fiber i) = w.orbitSize s O) ∧
    GammaHat d (w.orbitPerm s O).range ∧
    listGroup (w.orbitNumbered s O).gens = ⊤ ∧
    (w.orbitNumbered s O).gens.length ≤ w.orbitWidth s O ^ 2 ∧
    (w.orbitNumbered s O).gens.length ≤ Fintype.card P ^ 2 := by
  refine ⟨w.positionCount_pos s O,w.orbitSize_pos s O,?_,?_,w.orbitDisplay_fiber s O,
    w.orbitPermImage_class s O,(w.orbitNumbered s O).generated,w.orbitNumbered_short s O,
    w.orbitNumbered_le s O⟩
  · simpa only [Simple.sparseExponent,Nat.mul_zero,Nat.add_zero] using w.orbitSize_bound s O h
  rw [Job.Seed.orbitWidth,w.positionCount_eq]

include hs hn in
theorem localOrders (models : GI.CFSG.Factors) (hd : 5 ≤ d) (hp : p ≤ d) :
    Nat.clog 2 (Nat.card (w.OrbitImage s O)) ≤
        16 * max 2 (Nat.clog 2 d.factorial) *
          Module.finrank (ZMod p) ((w.orbitSystem s).Component O) ∧
    (∑ i : w.Orbit s, Nat.clog 2 (Nat.card (w.orbitPerm s i).range)) ≤
        16 * max 2 (Nat.clog 2 d.factorial) * N.dimension ∧
    (∑ i : w.Orbit s, Nat.clog 2 (Nat.card (w.orbitGamma s i).range)) ≤
        16 * max 2 (Nat.clog 2 d.factorial) * N.dimension :=
  ⟨w.orbitComponent_order s O hs hn models hd hp,w.orbitPermImage_order_sum s hs hn models hd hp,
    w.orbitImage_order_sum s hs hn models hd hp⟩

theorem descended (D : w.Orbit s) :
    let M := w.orbitFrame s O hs hn
    let y := w.orbitJob s O hs hn D
    M.action.Simple ∧ Function.Injective M.action.left ∧
    ¬ Principal M.action y.f ∧ 0 < M.dimension ∧ M.width = N.width ∧
    (∀ g : w.OrbitStab s O, y.f (w.orbitProject s O g) = (w.orbitSystem s).localOffset O g) ∧
    (∀ g : w.OrbitStab s O, M.action.act (w.orbitProject s O g) =
      ((w.orbitSystem s).localLinear O).act g) :=
  ⟨w.orbitFrame_simple s O hs hn,w.orbitFrame_faithful s O hs hn,
    w.orbitJob_nonprincipal s O hs hn D,w.orbitFrame_positive s O hs hn,
    w.orbitFrame_width s O hs hn,w.orbitJob_formula s O hs hn D,w.orbitFrame_action s O hs hn⟩

theorem entry (D : w.Orbit s) (r : (w.orbitFrame s O hs hn).Raw)
    (hr : answers r = {g | (w.orbitJob s O hs hn D).f g = (w.orbitJob s O hs hn D).target})
    (hl : ∀ z, r = some z → z.generators.length ≤ w.orbitWidth s O ^ 2) :
    answers (w.orbitEntry s O hs hn D r) =
      {g | (w.orbitLayer s).action.act O g = D ∧ x.f g - x.target ∈ (w.orbitSystem s).window D} := by
  apply w.orbitEntry_exact s O hs hn D r
  refine ⟨hr,?_⟩
  rw [Nat.card_fin,← sq]
  exact hl

#print axioms disjoint
#print axioms kernels
#print axioms inner
#print axioms domain
#print axioms localOrders
#print axioms GI.Abelian.Realize.permutation_order
#print axioms GI.Abelian.Realize.coordinate_order
#print axioms GI.Vector.Affine.Job.Seed.positionKernel_aut
#print axioms GI.Vector.Affine.Job.Seed.positionKernel_linear
#print axioms GI.Vector.Affine.Job.Seed.orbitComponent_dimension
#print axioms descended
#print axioms entry
#print axioms GI.Vector.Affine.Job.Seed.orbitEntry_log
#print axioms GI.Vector.Affine.Job.Seed.orbitFrame_bounds
#print axioms GI.Vector.Affine.Job.Seed.orbitLifts_kernel
#print axioms GI.Vector.Affine.Job.Seed.orbitLifted_length
#print axioms GI.Vector.Affine.Job.Seed.recognition_bound
#print axioms GI.Vector.Affine.Job.Seed.orbitFee_bound
#print axioms GI.FiniteAlgebra.PermutationProgram.layerProgram_spec
#print axioms GI.Faithful.Ordinary.OrbitSolver.correct
#print axioms GI.Faithful.Ordinary.OrbitSolver.priced

end Generic

open GI.Faithful.Layer GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) (c : Rules) (r : Tables.Rates)
    (models : GI.CFSG.Factors)

def budget := c.withOrbitEntries (Matching.rates r modelExponent) modelExponent

def classified : q.OrbitProcedure F w (budget c r) :=
  q.orbitProcedure F w hn ha hu c r models.aut

variable (f : ∀ u : F.Request (budget c r), u.val.Reply)

theorem matrix
    (hf : ∀ u ∈ (classified q F w hn ha hu c r models).dialogue.requests f,
      (GeneratorCoset.interpret (f u)).solutions =
        u.val.left.solutions ∩ u.val.right.solutions ∧
      ∀ z, f u = some z → z.generators.length ≤ u.val.measure ^ 8) :
    ∀ O D : q.OrbitRows F w,
      answers ((classified q F w hn ha hu c r models).dialogue.run f O D) =
        {g | (w.orbitLayer (q.gamma F)).action.act O g = D ∧
          q.leaf.job.f g - q.leaf.job.target ∈ (w.orbitSystem (q.gamma F)).window D} :=
  (classified q F w hn ha hu c r models).correct f hf

theorem price :
    let t := (classified q F w hn ha hu c r models).dialogue
    (∀ O D z, t.run f O D = some z →
      z.generators.length ≤ Nat.log 2 (Nat.card q.leaf.frame.G) ∧
      z.generators.length ≤ Nat.card (Pair (j.single hd).points) *
        Nat.card (Pair (j.single hd).points)) ∧
    t.localCost f ≤ (budget c r).prices.work.eval (Scales.mk d).F j.measure ∧
    (t.requests f).length ≤ (budget c r).prices.calls.eval (Scales.mk d).P j.measure ∧
    ∀ u ∈ t.requests f, u.val.measure ≤ (budget c r).prices.bits.eval (Scales.mk d).P j.measure :=
  ⟨(classified q F w hn ha hu c r models).short f,
    (classified q F w hn ha hu c r models).priced f⟩

theorem requests :
    let t := (classified q F w hn ha hu c r models).dialogue
    ∀ u ∈ t.requests f,
      u.val.topLog ≤ (F.topLog + F.maxLog + 1) * c.ambient.eval
        (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
      u.val.B.degree + 1 ≤ (F.maxLog + 1) * (budget c r).base.eval
        (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
      (F.topLog = 0 → u.val.J.logIndex ≤ (d + 2 + Nat.clog 2 j.measure)^c.index) := by
  intro t u _
  have ht := u.property.top
  have hi := u.property.index
  have ht' : (budget c r).ambient = c.ambient :=
    c.orbitEntries_ambient (Matching.rates r modelExponent) modelExponent
  have hi' : (budget c r).index = c.index :=
    c.orbitEntries_index (Matching.rates r modelExponent) modelExponent
  rw [ht'] at ht
  rw [hi'] at hi
  exact ⟨ht,u.property.degree,hi⟩

include hn ha hu models in
theorem ledger :
    (∀ O : q.OrbitRows F w, w.positionCount (q.gamma F) O ≤
      Nat.log 2 (Nat.card (q.OrbitK F w O)) ∧
      Nat.clog 2 (Nat.card (q.OrbitK F w O)) ≤ F.maxLog) ∧
    (∑ O : q.OrbitRows F w, Nat.clog 2 (Nat.card (q.OrbitK F w O))) ≤
      16 * max 2 (Nat.clog 2 d.factorial) * q.leaf.frame.dimension ∧
    (∏ O : q.OrbitRows F w, Nat.card (q.OrbitK F w O)) ≤
      2 ^ (16 * max 2 (Nat.clog 2 d.factorial) * q.leaf.frame.dimension) := by
  refine ⟨fun O => ⟨?_,q.orbit_log F w hn ha O hu⟩,q.orbit_log_sum F w hn models,
    q.orbit_log_product F w hn models⟩
  rw [w.positionCount_eq]
  exact w.orbitImage_positions (q.gamma F) O q.leaf.simple hn (q.orbit_core F w hn ha)

#print axioms ledger
#print axioms requests
#print axioms classified
#print axioms matrix
#print axioms price
#print axioms GI.Faithful.Ordinary.Rules.orbitEntries_kit
#print axioms GI.Faithful.Ordinary.Elementary.Task.runOrbitEntries_exact
#print axioms GI.Faithful.Ordinary.Elementary.Task.runOrbitEntries_priced
#print axioms GI.Faithful.Ordinary.Elementary.Task.orbitProcedure

end GI.Verification.OrbitActionAudit
