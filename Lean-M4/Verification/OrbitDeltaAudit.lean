import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaProcedure
import Isomorphism.Frames

/-!
# Independent checks of the exact simple-domain variant

The degree and the automorphism action agree with the natural
model at every alternating degree at least seven. The complete
procedure uses the same enlarged rules as the general alphabet.
-/

noncomputable section

namespace GI.Verification.OrbitDeltaAudit

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport Subgroup

section Generic

attribute [local instance] Job.Seed.image_decidable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

open GI.Abelian.Realize GI.Tables.Label.Decode

theorem chosen :
    let z := w.orbitDelta s O
    (∀ v, 7 ≤ v → (w.Reference s O ≃* Alt v) →
      w.deltaWidth s O = Nat.card (w.OrbitPosition s O) * v) ∧
    (Simple.NaturalAlternating (w.Reference s O) →
      ∃ hv : 7 ≤ z.degree, ∃ e : w.Reference s O ≃* Alt z.degree,
        z.action = (decode hv).comp (MulAut.congr e).toMonoidHom ∧
        ∀ t, z.action (MulAut.conj t) = (e t).val) ∧
    (¬ Simple.NaturalAlternating (w.Reference s O) →
      w.deltaWidth s O = Nat.card (w.OrbitPosition s O) * Nat.card (w.Reference s O) ∧
      ∃ e : w.Reference s O ≃ Fin z.degree, ∀ u : MulAut (w.Reference s O), ∀ t,
        z.action u (e t) = e (u t)) :=
  ⟨fun _ hv e => w.deltaWidth_natural s O hv e,(w.orbitDelta s O).exact_natural,
    fun h => ⟨w.deltaWidth_regular s O h,(w.orbitDelta s O).exact_regular h⟩⟩

theorem exactDisjoint (g : w.OrbitStab s O) (i : w.OrbitPosition s O)
    (b : Fin (w.orbitDelta s O).degree) :
    let e := Wreath.blockLetters (w.positionRank s O) (w.orbitDelta s O).degree
    let y := w.orbitAut s O g
    (w.deltaAction s O (w.orbitProject s O g))⁻¹ (e (i,b)) =
      e (y.outer⁻¹ i,((w.orbitDelta s O).action (y.base i))⁻¹ b) := by
  rw [w.deltaAction_project]
  exact Wreath.disjoint_apply _ _ _ _ _

include hs hn in
theorem sameImage (D : w.Orbit s) :
    Function.Injective (w.deltaAction s O) ∧
    (w.deltaPerm s O).ker = (w.orbitAffine s O).toPerm.ker ∧
    (w.deltaNumbered s O).gens.length ≤ w.deltaWidth s O ^ 2 ∧
    w.deltaWidth s O ≤ w.orbitWidth s O ∧
    (w.deltaFrame s O hs hn).action.Simple ∧
    Function.Injective (w.deltaFrame s O hs hn).action.left ∧
    ¬ Principal (w.deltaFrame s O hs hn).action (w.deltaJob s O hs hn D).f ∧
    (w.orbitProject s O) ⁻¹' (w.deltaJob s O hs hn D).solutions = w.orbitHits s O D :=
  ⟨w.deltaAction_injective s O,w.deltaPerm_affine s O hs hn,w.deltaNumbered_short s O,
    w.deltaWidth_le s O,w.deltaFrame_simple s O hs hn,w.deltaFrame_faithful s O hs hn,
    w.deltaJob_nonprincipal s O hs hn D,w.deltaJob_exact s O hs hn D⟩

theorem smallCharts {G X : Type} [Group G] [Finite G] [DecidableEq G]
    [Fintype X] [DecidableEq X] (A : Service.Domain G X)
    (l : List G) (hl : listGroup l = ⊤) {v : ℕ} (c : SmallAlt.Plan v) :
    (c.search A l hl = none ↔ ¬ Nonempty (G ≃* Alt v)) ∧
    (A.order l = v.factorial / 2 →
      (ChainElements.read (ChainElements.chain A l)).length ≤ 20160 ∧
      ChainElements.products (ChainElements.chain A l) ≤ Fintype.card X * 20160) :=
  ⟨c.none_iff A l hl,fun h => ⟨c.length A l h,c.products A l h⟩⟩

#print axioms chosen
#print axioms exactDisjoint
#print axioms sameImage
#print axioms smallCharts
#print axioms SmallAlt.seven
#print axioms SmallAlt.eight
#print axioms SmallAlt.Plan.normalize
#print axioms SmallAlt.Plan.search
#print axioms PairTest.sound
#print axioms PairTest.recover
#print axioms ChainElements.complete
#print axioms Delta.compute
#print axioms GI.Vector.Affine.Job.Seed.smallChart_lists
#print axioms GI.Vector.Affine.Job.Seed.smallChart_pair
#print axioms GI.Vector.Affine.Job.Seed.deltaFee_same
#print axioms GI.Vector.Affine.Job.Seed.runDeltaEntry_exact
#print axioms GI.Vector.Affine.Job.Seed.runDeltaEntry_same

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

variable (f : ∀ u : F.Request (budget c r), u.val.Reply)

def exactProcedure : q.OrbitProcedure F w (budget c r) :=
  q.deltaProcedure F w hn ha hu c r models.aut

theorem exactMatrix
    (hf : ∀ u ∈ (exactProcedure q F w hn ha hu c r models).dialogue.requests f,
      (GeneratorCoset.interpret (f u)).solutions =
        u.val.left.solutions ∩ u.val.right.solutions ∧
      ∀ z, f u = some z → z.generators.length ≤ u.val.measure ^ 8) :
    ∀ O D : q.OrbitRows F w,
      answers ((exactProcedure q F w hn ha hu c r models).dialogue.run f O D) =
        {g | (w.orbitLayer (q.gamma F)).action.act O g = D ∧
          q.leaf.job.f g - q.leaf.job.target ∈ (w.orbitSystem (q.gamma F)).window D} :=
  (exactProcedure q F w hn ha hu c r models).correct f hf

theorem exactPrice :
    let t := (exactProcedure q F w hn ha hu c r models).dialogue
    (∀ O D z, t.run f O D = some z →
      z.generators.length ≤ Nat.log 2 (Nat.card q.leaf.frame.G) ∧
      z.generators.length ≤ Nat.card (Pair (j.single hd).points) *
        Nat.card (Pair (j.single hd).points)) ∧
    t.localCost f ≤ (budget c r).prices.work.eval (Scales.mk d).F j.measure ∧
    (t.requests f).length ≤ (budget c r).prices.calls.eval (Scales.mk d).P j.measure ∧
    ∀ u ∈ t.requests f, u.val.measure ≤ (budget c r).prices.bits.eval (Scales.mk d).P j.measure :=
  ⟨(exactProcedure q F w hn ha hu c r models).short f,
    (exactProcedure q F w hn ha hu c r models).priced f⟩

theorem exactRequests :
    let t := (exactProcedure q F w hn ha hu c r models).dialogue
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

#print axioms exactProcedure
#print axioms exactMatrix
#print axioms exactPrice
#print axioms exactRequests
#print axioms GI.Faithful.Ordinary.Elementary.Task.runDeltaEntries_exact
#print axioms GI.Faithful.Ordinary.Elementary.Task.runDeltaEntries_priced
#print axioms GI.Faithful.Ordinary.Elementary.Task.deltaProcedure

end GI.Verification.OrbitDeltaAudit
