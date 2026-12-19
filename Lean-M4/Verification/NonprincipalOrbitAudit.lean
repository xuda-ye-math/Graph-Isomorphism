import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Nonprincipal.Execution
import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Cut
import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Width
import GIReduce.Bound.Ordinary.Nonprincipal.Active
import GIReduce.Bound.Ordinary.Nonprincipal.Cover
import GIReduce.Bound.Ordinary.Nonprincipal.Center
import GIReduce.Bound.Ordinary.Nonprincipal.Path
import GIReduce.Bound.Ordinary.Nonprincipal.Equation

/-!
# The nonprincipal branch of an active elementary equation

The checks below expand the orbit-sum, kernel, quota, transport,
trace and counting conclusions. Semantic assumptions are restricted
to the executed part of the dialogue. All charges use arbitrary
replies, including those which fail the promised correctness test.
-/

noncomputable section

open scoped GI.Vector.Affine.Job.Seed.DirectTables

namespace GI.Verification.NonprincipalOrbitAudit

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Abelian.Types Subgroup

section Generic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem decomposition :
    (∀ i j, w.orbitOf s i = w.orbitOf s j ↔ ∃ g ∈ listGroup s, w.labels.act i g = j) ∧
    (w.orbitSystem s).piece O = ⨆ i, ⨆ _ : w.orbitOf s i = O, w.system.piece i ∧
    (∀ v, v ∈ (w.orbitSystem s).window O ↔
      ∀ i, w.orbitOf s i = O → v ∈ w.system.window i) ∧
    IsCompl ((w.orbitSystem s).window O) ((w.orbitSystem s).piece O) ∧
    ∑ D : w.Orbit s, Module.finrank (ZMod p) ((w.orbitSystem s).Component D) = N.dimension :=
  ⟨w.orbit_eq s,w.orbit_piece s O hs hn,w.orbit_window s O,w.orbit_complement s O hs hn,
    w.orbit_dimensions s hs hn⟩

theorem kernels (hp : 0 < N.dimension)
    (hu : w.U.map N.action.left.rangeRestrict ≤ (listGroup s).map N.action.left.rangeRestrict) :
    let a := w.orbitType s O hs hp hn
    (w.orbitAffine s O).toPerm.ker = (w.orbitConjugation s O).ker ∧
    ((w.orbitSystem s).localLinear O).left.ker = (w.orbitConjugation s O).ker ∧
    Solvable.part a ≤ (w.orbitSystem s).piece O ∧
    (w.orbitGamma s O).ker = (component a).left.ker ∧
    (w.orbitGamma s O).ker = (model a).left.ker ∧
    GI.Abelian.Types.degree a ≤ Module.finrank (ZMod p) ((w.orbitSystem s).Component O) :=
  ⟨w.orbit_affine_kernel s O hs hn,w.orbit_linear_kernel s O hs hn,
    w.orbitType_inside s O hs hp hn hu,w.orbitType_kernel s O hs hp hn hu,
    w.orbit_simple_kernel s O hu hs hn _ (w.orbitType_inside s O hs hp hn hu),
    w.orbitType_degree s O hs hp hn hu⟩

theorem synchronized {Q : Type} [Group Q] (t : Projection (listGroup s) Q)
    {m : ℕ} (σ : Q →* Equiv.Perm (Fin m)) (hσ : Function.Injective σ) :
    (w.orbitMatrix s t).together ⁻¹' (w.orbitMatrix s t).solutions =
      {g | x.f g = x.target} ∧
    (w.orbitChart s O t σ).ker = (w.orbitFactors s t hs hn).denote.ker ∧
    Function.Bijective (w.orbitDenote s O t σ hs hn hσ) ∧
    w.orbitChartDegree s O m = m + ((w.orbitLayer s).count + w.points.length * w.orbitSize s O) :=
  ⟨w.orbit_pullback s t hs,w.orbitChart_kernel s O t σ hσ hs hn,
    w.orbitDenote_bijective s O t σ hσ hs hn,w.orbitChartDegree_eq s O⟩

#print axioms decomposition
#print axioms kernels
#print axioms synchronized
#print axioms GI.Vector.Affine.Job.Seed.orbit_constituent
#print axioms GI.Vector.Affine.Job.Seed.orbitType_faithful
#print axioms GI.Vector.Affine.Job.Seed.orbitStep_correct
#print axioms GI.Vector.Affine.Job.Seed.orbitStep_direct

end Generic

open GI.Faithful.Layer GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Tables.Rates}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (g : q.OrbitAnswers F w c)

include hu in
theorem quota (O : q.OrbitRows F w) :
    let a := q.orbitLabel F w hn O
    let i := q.orbitSlot F w hn ha O
    i ∈ q.supporters F ha a ∧
    IsSection (q.Above F i) (q.OrbitK F w O) ∧
    B.characteristic U ^ GI.Abelian.Types.degree a * Nat.card (q.OrbitK F w O) ≤
      Nat.card (q.Below F i) ∧
    Nat.card (q.OrbitK F w O) < Nat.card (F.Part i) ∧
    Nat.clog 2 (Nat.card (q.OrbitK F w O)) ≤ F.maxLog ∧
    w.positionCount (q.gamma F) O ≤ F.maxLog :=
  ⟨q.orbitSlot_mem F w hn ha O,q.orbit_section F w hn ha O hu,q.orbit_quota F w hn ha O hu,
    q.orbit_strict F w hn ha O hu,q.orbit_log F w hn ha O hu,q.orbit_positions F w hn ha O hu⟩

theorem witness (O : q.OrbitRows F w)
    (hl : (F.partSlice (some false)).group ≤ B.group) (ht : U.group ≤ F.leftover.group)
    (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    let i := q.orbitSlot F w hn ha O
    IsSection (F.Upper i) (q.OrbitK F w O) ∧
    Height.height (q.OrbitK F w O) ≤ Height.height (F.Part i) - 1 :=
  ⟨q.orbit_witness F w hn ha O hl ht,q.orbit_drop F w hn ha O hl ht models estimates⟩

theorem solver (ht : T.Correct) (hp : T.Priced)
    (hg : ∀ t ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g, t.Good hn (g t)) :
    let b := (q.runNonprincipal F w hn ha hu he H T h).run g
    answers b = {z | q.leaf.job.f z = q.leaf.job.target} ∧
    ∀ u, b = some u → u.generators.length ≤
      Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points) :=
  q.runNonprincipal_correct F w hn ha hu he H T h g ht hp hg

theorem normalized (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u, Task.OrbitTicket.ordinary u ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g →
      u.val.Good (q.orbitOld F w g u)) :
    ∀ y ∈ q.orbitTrace F w hn ha hu he H T h g,
      y.Normalized (q.orbitInterpret F w hn) (q.orbitStructure F w hn).top
        (q.orbitStructure F w hn).product :=
  q.orbitTrace_direct F w hn ha hu he H T h g ht hp hf

theorem accounting (hp : T.Priced) :
    let D := q.runNonprincipal F w hn ha hu he H T h
    let A := q.orbitTrace F w hn ha hu he H T h g
    A.length ≤ 1 ∧
    (∀ y ∈ A, y.first.length ≤ (q.orbitCounts F w).left ∧
      y.second.generators.length ≤ (q.orbitCounts F w).right) ∧
    (A.map (fun _ => ∏ O : q.OrbitRows F w, B.characteristic U ^ q.orbitDimension F w O)).prod ≤
      Nat.card q.leaf.frame.V ∧
    (A.map (fun _ => (q.orbitMass F w : ℝ)^4)).sum ≤
      16 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ)^4 ∧
    D.localCost g ≤ (OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure ∧
    (D.requests g).length ≤ (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure :=
  ⟨q.orbitTrace_count F w hn ha hu he H T h g,
    fun y hy => q.orbitCount_lists F w y (q.orbitTrace_sizes F w hn ha hu he H T h g y hy),
    q.orbitTrace_product F w hn ha hu he H T h g,q.orbitTrace_fourth F w hn ha hu he H T h g,
    q.runNonprincipal_priced F w hn ha hu he H T h g hp⟩

#print axioms quota
#print axioms witness
#print axioms solver
#print axioms normalized
#print axioms accounting
#print axioms Task.orbit_pointwise
#print axioms Task.orbit_admissible
#print axioms Task.orbit_uniform
#print axioms Task.orbit_charges
#print axioms Task.orbitRead_eq
#print axioms Task.orbit_moves
#print axioms Task.orbit_full
#print axioms Task.orbitFirst_exact
#print axioms Task.orbitFirst_priced
#print axioms Task.orbitSecond_correct
#print axioms Task.orbitFragment
#print axioms Ordinary.Frame.Equation.orbit_price
#print axioms Ordinary.Frame.Equation.orbit_step
#print axioms Ordinary.Frame.Equation.orbit_copy_step
#print axioms Ordinary.Frame.Equation.resolveShape
#print axioms Completion.Orbit.correct
#print axioms Completion.Orbit.product
#print axioms Completion.Orbit.count
#print axioms Completion.Orbit.priced

open GI.Abelian.Preliminary GI.Faithful.Ordinary.Frame

theorem presented :
    let C := q.orbitPresentation F w
    let D := q.orbitStructure F w hn
    let p := q.orbitInterpret F w hn
    Function.Bijective p ∧ C.top = D.top.comp p ∧ listGroup C.roots = C.top.ker ∧
      C.invisible = [] ∧ listGroup C.invisible = p.ker ∧ Clips p D.top D.product C.clip ∧
      (∀ i, i ∈ C.rows) := by
  have t := q.orbitPresentation_valid F w hn
  exact ⟨q.orbitInterpret_bijective F w hn,t.top,(q.orbitPresentation F w).generated,rfl,
    t.denominator,t.clip,(q.orbitPresentation F w).complete⟩

theorem path {R : Ordinary.Frame j} {p : GI.Bound.Monomial} {e b : ℕ}
    (y : OrbitSolver.Payload R p e hd k) {u : Internal d} {P : Ordinary.Frame u}
    (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (ord : Simple.ExceptionalOrder.{0} d a) (sparse : Simple.sparseExponent a 0 + 2 ≤ b)
    (entry : P.Entry y.frame) :
    y.state.label.Step P.taskLabel ∧ y.state.localLog ≤ (Mixed.ordinary P).localLog ∧
      y.state.topLog ≤ (Mixed.ordinary P).topLog ∧
      Mixed.Growth (Mixed.factor d b) (Mixed.ordinary P) y.state ∧
      Mixed.Edge d (Mixed.factor d b) (Mixed.ordinary P) y.state :=
  ⟨y.step models estimates entry,
    (y.task.orbit_local y.frame y.seed y.live y.equation.live y.equation.source.inside).trans entry.order,
    (y.task.top_size y.frame y.exact).trans entry.top,
    y.task.orbit_growth y.frame y.seed y.live y.inside.1 y.inside.2 entry ord sparse,
    y.edge models estimates ord sparse entry⟩

#print axioms presented
#print axioms path
#print axioms Task.orbitRaised_simulation
#print axioms Task.orbitFirst_only
#print axioms Task.orbitRaisedFragment
#print axioms Task.orbitPresentation_valid
#print axioms Task.orbit_clips
#print axioms Task.orbit_reset
#print axioms Task.orbit_growth
#print axioms OrbitSolver.Payload.edge
#print axioms OrbitSolver.Payload.packet
#print axioms OrbitSolver.trackedPorts
#print axioms OrbitSolver.grant
#print axioms OrbitSolver.active
#print axioms OrbitSolver.activeCopy
#print axioms GI.Abelian.Preliminary.Cover.Chart.Valid.center_structure
#print axioms GI.Abelian.Preliminary.Cover.Chart.Valid.center_bound
#print axioms GI.Abelian.Preliminary.Cover.Chart.Valid.run_spec

include ha in
theorem center (models : GI.CFSG.Factors) :
    GI.Abelian.Preliminary.Cover.Chart.CenterBound (q.orbitCenter F w hn)
      (q.orbitStructure F w hn).top (q.orbitMass F w) :=
  q.orbitCenter_bound F w hn ha models

theorem run {R : Ordinary.Frame j} {p : GI.Bound.Monomial} {e : ℕ}
    (y : OrbitSolver.Payload R p e hd k) (f : y.Service)
    (hf : ∀ s ∈ y.script.requests f, y.stageGood s (f s)) :
    Stage.Schedule (y.script.requests f) ∧ y.script.localCost f = 0 ∧
      Tables.Compact (y.task.orbitDegree y.frame y.seed) (y.finish (y.script.run f)) ∧
      y.Good (y.finish (y.script.run f)) :=
  ⟨(y.schedule f).1,(y.schedule f).2,y.finish_compact _,y.correct f hf⟩

#print axioms center
#print axioms run
#print axioms Task.orbitScript_spec
#print axioms OrbitSolver.Payload.execute
#print axioms GI.Abelian.Preliminary.Cover.Chart.Layout.Linked.count
#print axioms GI.Abelian.Preliminary.Cover.Chart.Valid.cut

end GI.Verification.NonprincipalOrbitAudit
