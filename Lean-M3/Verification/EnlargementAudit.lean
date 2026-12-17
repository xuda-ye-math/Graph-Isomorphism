import GIReduce.Bound.Height.Initial.Scale
import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Schedule
import GIReduce.Bound.Height.Align.Solve
import GIReduce.Bound.Ordinary.Canonical.Solver

/-!
# Audit of enlargement, restoration and finite lift registers

Check the actual top, cover degree and subgroup of recovered elements.
The mass and potential estimates refer to the same internal problem.
The solver test permits arbitrary lift functions on unregistered points.
-/

namespace GI.Verify.Enlargement

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked GI.Height

variable {d m s k n : ℕ} {G Q : Type} [Group G] [Group Q]
    (x : Presented d m s k n G Q) (z : GeneratorCoset x.P.hull)
    {j : Internal d} (F : Frame j)

theorem one_side (r : (x.request z).Reply) :
    let H := x.frame z
    H.top.ker = H.kernel ∧ H.topLog = Nat.clog 2 (Nat.card Q) ∧
    (x.request z).degree = s+n ∧ H.m ≤ n+1 ∧ (x.request z).Compact ∧
    (x.request z).measure ≤ (s+n+2)^5 ∧
    (∀ a, x.restored z r = some a → a.generators.length ≤ (s+n)^2) ∧
    ((x.request z).Good r → ∀ y, y ∈ (GeneratorCoset.interpret (x.restored z r)).solutions ↔
      y ∈ z.solutions ∧ ∃ g : G, x.P.top g = x.P.read y ∧ x.P.points g = x.P.value y) := by
  refine ⟨x.frame_exact z,x.frame_top z,rfl,x.frame_cells z,x.request_compact z,
    x.request_size z,x.restored_short z r,?_⟩
  intro hr y
  rw [show (GeneratorCoset.interpret (x.restored z r)).solutions = _ from x.restored_exact z hr]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,rfl,rfl⟩
  rintro ⟨g,hq,hp⟩
  exact ⟨g,x.P.ext hq (Equiv.Perm.ext_iff.mp hp)⟩

theorem grouped [Finite G] (u : GeneratorCoset x.grouped.P.hull)
    (hu : 0 < (x.grouped.frame u).taskMass)
    (h : ∀ i, x.Minimal i → Nontrivial (x.Source i) →
      potential (x.Source i) ≤ F.taskPotential - 1/512 ∨
      ∃ (D : Subgroup (x.Source i)) (_ : D.Normal), Group.IsPerfect D ∧
        (∀ N : Subgroup (x.Source i), N.Normal → N ≠ ⊥ → D ≤ N) ∧
        (Nontrivial (x.Source i ⧸ D) → potential (x.Source i ⧸ D) ≤ F.taskPotential - 1/512)) :
    let H := x.grouped.frame u
    (∑ i, mass (H.Part i)) ≤ (∑ i, mass (x.Source i)) ∧
      H.taskPotential + 1/2^15 ≤ F.taskPotential ∧ H.taskLabel.rank < F.taskLabel.rank := by
  have hb : ∀ i, x.Minimal i → Nontrivial (x.Source i) → x.Affordable (F.taskPotential-1/512) i := by
    intro i hm hi
    rcases h i hm hi with hh | ⟨D,hn,hp,hc,hq⟩
    · exact Or.inl hh
    exact Or.inr ⟨D,hn,⟨hp,hc⟩,hq⟩
  exact ⟨x.frame_mass u,(x.frame_step F u hb hu).2,x.frame_rank F u hb hu⟩

theorem register :
    (∑ i, (F.lookup i).length) ≤ j.measure^4 ∧
    (∀ i k, (F.normalized.lift i k).val * (F.lift i k).val⁻¹ ∈ j.cover.denominator) ∧
    (F.normalized.top.ker = F.normalized.kernel ↔ F.top.ker = F.kernel) ∧
    F.normalized.taskLabel = F.taskLabel :=
  ⟨F.register.total_length,F.register.discrepancy,F.normalized_exact,F.normalized_label⟩

theorem normalized {c : Rules} (A : Exact.Solver c d)
    (hc : A.OnTables) (hp : A.TablesPriced) :
    A.normalized.Correct ∧ A.normalized.Priced :=
  ⟨A.normalized_correct_of_tables hc,A.normalized_priced_of_tables hp⟩

section Layers

open Frame.Stage

variable {a : ℕ} {r : Tables.Rates} {b : Bool}
    (u : F.Stage b) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (ord : Simple.ExceptionalOrder.{0} d a) (T : Tables.Reduction r d)
    (work calls : Monomial) (index : ℕ)

abbrev requests := F.Request (layerRules a r work calls index)

variable (resolve : ∀ q : u.Ticket w,
      Query (fun y : requests F (a := a) (r := r) work calls index => y.val.Reply) q.Reply)
    (f : ∀ y : requests F (a := a) (r := r) work calls index, y.val.Reply)

theorem projected (ht : T.Correct) (hp : T.Priced) :
    let U := supply a r work calls index j
    let L := u.intersect w ord T U resolve
    let visits := u.descendants w ord T U resolve f
    Tables.Compact (j.degree+j.degree) (L.run f) ∧ visits.length ≤ 2 ∧
      ((∀ y ∈ L.requests f, y.val.Good (f y)) →
        (∀ q ∈ visits, (∀ y ∈ (resolve q).requests f, y.val.Good (f y)) →
          q.job.Good ((resolve q).run f)) →
        (Frame.Stage.Job.rows (s := u) w).Good (L.run f)) :=
  ⟨u.intersect_short w ord T _ resolve f,u.descendants_length w ord T _ resolve f,
    u.intersect_exact w ord T _ resolve f ht hp⟩

theorem first_children (v : F.Stage false) (q : v.Ticket w)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hd : 5 ≤ d) :
    q.frame.Exact ∧ q.job.Compact ∧ q.frame.topLog ≤ F.topLog ∧ q.frame.maxLog ≤ F.maxLog ∧
      q.frame.taskMass ≤ 20480 * F.activeMass false ∧
      ((q.frame.taskMass = 0 ∧ q.frame.Reached hd) ∨ (0 < q.frame.taskMass ∧
        q.frame.taskPotential + 1/2^15 ≤ F.taskPotential ∧
        q.frame.taskLabel.rank < F.taskLabel.rank)) :=
  ⟨q.exact_frame,q.compact,(v.child_controls w q).1,(v.child_controls w q).2,
    (v.source w).ticket_classified models false (v.contains w) q,
    F.edge q.frame hd (Frame.Stage.child_step w q models estimates)⟩

end Layers

section Recursion

open GI.Tasks Frame.Tariff

set_option exponentiation.threshold 1024

theorem untrimmed {a : ℕ} {u : Internal d} {H : Frame u} (h : F.OrdinaryPath a H n)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    n + H.taskLabel.rank ≤ F.taskLabel.rank ∧
    u.degree ≤ (Frame.coverPower a).eval (Scales.mk d).P j.measure ∧
    u.measure ≤ (Frame.packetPower a).eval (Scales.mk d).P j.measure ∧
    (∀ c, F.Bridge H (c.atRoot (Frame.packetPower a)) c) :=
  ⟨h.length,h.full_degree models estimates,h.full_measure models estimates,
    fun c => Frame.Scope.bridge F H c (h.scope models estimates)⟩

theorem mixed_count {c : Rules} (A : F.Execution c) (f : F.ShortAnswers c)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : A.program.Balanced) :
    A.program.count f A.root ≤ j.measure ^ (GI.Bound.HeightScale.visitExponent) :=
  A.count f models estimates h

universe i

theorem mixed_schedule {t : Frame.Tariff} {hd : 5 ≤ d} (S : t.Services hd k)
    (size : t.Sized)
    (D : ∀ {u : Internal d} (H : Frame u), H.Exact → 0 < H.taskMass → Controller.{i} H t hd k) :
    let A : Exact.Registered t.rules.aggregate d hd S.order := S.registered size D
    A.Correct ∧ A.Priced :=
  ⟨S.registered_correct size D,S.registered_priced size D⟩

theorem raised_schedule {t : Frame.Raised.Plan} {hd : 5 ≤ d} (S : t.Services hd k)
    (size : t.Sized)
    (D : ∀ {u : Internal d} (H : Frame u), H.Exact → 0 < H.taskMass →
      Frame.Raised.Plan.Controller.{i} H t hd k) :
    let A : Exact.Registered t.rules.aggregate d hd S.order := S.registered size D
    A.Correct ∧ A.Priced :=
  ⟨S.registered_correct size D,S.registered_priced size D⟩

theorem reached_budget {e : ℕ} (y : Frame.Mixed.State) (h : Frame.Mixed.Reached F e y)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    let b := (Frame.Mixed.power e).eval (Scales.mk d).P j.measure
    y.cover + 2 ≤ b ∧ y.volume ≤ b ∧ y.mass ≤ b ∧ y.localLog ≤ F.maxLog ∧
      CurrentTop.Trace (Frame.Mixed.power e) d j.measure F.taskLabel F.topLog y.label y.topLog :=
  ⟨Frame.Mixed.Reached.full_degree h models estimates,
    Frame.Mixed.Reached.full_volume h models estimates,
    Frame.Mixed.Reached.full_mass h models estimates,h.localOrder,
    Frame.Mixed.Reached.current h models estimates⟩

theorem reached_schedule {t : Frame.Raised.Plan} {hd : 5 ≤ d} {e : ℕ} (S : t.Services hd k)
    (price : Frame.Mixed.Budget t e)
    (D : ∀ {u : Internal d} (H : Frame u), H.Exact → 0 < H.taskMass →
      Frame.Mixed.Controller.{i} H t e hd k) :
    let A : Exact.Registered t.rules.aggregate d hd S.order :=
      Frame.Mixed.registered S price D
    A.Correct ∧ A.Priced :=
  ⟨Frame.Mixed.registered_correct S price D,Frame.Mixed.registered_priced S price D⟩

end Recursion

#print axioms one_side
#print axioms grouped
#print axioms register
#print axioms normalized
#print axioms projected
#print axioms first_children
#print axioms Frame.Stage.intersect_priced
#print axioms Frame.Stage.descendants_mass
#print axioms Paired.dispatch_exact
#print axioms Paired.dispatch_priced
#print axioms untrimmed
#print axioms mixed_count
#print axioms mixed_schedule
#print axioms Frame.Bridge.network_valid
#print axioms Frame.Bridge.active_priced
#print axioms Frame.ActiveStep.mixed_balanced
#print axioms Tasks.Branch.vector
#print axioms raised_schedule
#print axioms Frame.Raised.terminal_index
#print axioms Frame.Raised.TopService.resolve
#print axioms Frame.Raised.Plan.Services.ordinary
#print axioms Frame.Raised.Plan.Services.fromTrace
#print axioms Frame.Raised.Comparison.program_fourth
#print axioms Paired.focusDispatch_exact
#print axioms Paired.focusDispatch_priced

#print axioms reached_budget
#print axioms reached_schedule
#print axioms Frame.Mixed.Growth.principal
#print axioms Frame.Mixed.Edge.ordinary_step
#print axioms Frame.Mixed.Edge.attachment
#print axioms Frame.Mixed.Reached.terminal
#print axioms Frame.Mixed.resumePort

end GI.Verify.Enlargement


