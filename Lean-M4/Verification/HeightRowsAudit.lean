import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Height.Rows.Alternating
import GIReduce.Bound.Height.Align.Central
import GIReduce.Bound.Height.Routes.Visited

/-!
# Independent checks of the actual conjugation rows

All subgroups and images in the statements are those of the
computed displays on the original frame. Conditions on group
classification and outer groups are explicit. The paired layer is
checked independently of those two assumptions. The routed dialogue
uses its actual classification and table inputs. It retains explicit
service requirements for the unimplemented callbacks.
-/

namespace GI.Verify.HeightRows

open GI.Faithful GI.Faithful.Ordinary GI.Height Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem kernel (g : j.cover.group) :
    F.numberedMarks b g = 1 ↔
      ∀ w : j.cover.group, w ∈ (F.partSlice (some b)).group →
        j.cover.project (g * w * g⁻¹) = j.cover.project w := by
  rw [← MonoidHom.mem_ker,F.numberedMarks_ker,MonoidHom.mem_ker,F.marked_iff]

variable {F} (x : F.RowSource)

theorem rows (a c : F.Active b) :
    x.rowOf b a = x.rowOf b c ↔
      ∃ g : j.cover.group, g ∈ listGroup x.generators ∧ g ∈ F.kernel ∧
        F.activeSlots b g a = c := by
  rw [x.same_row]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.val.val,g.val.property,(x.kernel_iff g.val).mp g.property,hg⟩
  rintro ⟨g,hd,hk,he⟩
  exact ⟨⟨⟨g,hd⟩,(x.kernel_iff _).mpr hk⟩,he⟩

theorem display {c : ℕ} (hc : GI.Simple.ExceptionalOrder.{0} d c) :
    let p := x.display b
    Function.Surjective p.owner ∧
    (∀ i g, p.owner (p.points.act i g) = p.rows.act (p.owner i) g) ∧
    (∀ g : x.D, g.val ∈ F.kernel → p.rows.toPerm g = 1) ∧
    GammaHat d p.points.toPerm.range ∧
    p.n ≤ ((GI.Scales.mk d).P * j.measure)^(33 + c) ∧
    ∀ r, Nat.card (p.Fiber r) ≤ (GI.Scales.mk d).P^(33 + c) * F.maxLog := by
  have h := x.display_bounded b hc
  exact ⟨(x.display b).onto,(x.display b).equivariant,
    fun g hg => (x.display b).trivial ((x.kernel_iff g).mpr hg),h.classBound,
    by simpa only [GI.Simple.sparseExponent,mul_zero,add_zero] using h.degree,
    fun r => by simpa only [GI.Simple.sparseExponent,mul_zero,add_zero] using h.width r⟩

theorem local_group (r : x.Row b) (h : x.Contains b) :
    let P := x.P b r
    let W := x.core b r h
    let K := F.Part (x.slot b r)
    P = ((x.presented b).P.cut r).range ∧ IsSection K P ∧ IsSection (K ⧸ GI.Height.terminal K) (P ⧸ W) ∧
      Nat.card (x.Orbit b r) ≤ Nat.log 2 (Nat.card K) ∧
      Nonempty (W ≃* (x.Orbit b r → x.T b r)) ∧
      MinimalNormal W ∧ centralizer (W : Set P) = ⊥ ∧
      ∀ N : Subgroup P, N.Normal → N ≠ ⊥ → W ≤ N :=
  ⟨rfl,x.row_section b r,x.upper_section b r h,x.orbit_log b r,⟨x.power b r h⟩,
    x.core_minimal b r h,x.core_centralizer b r h,fun N hn => @Frame.RowSource.core_le d j F x b r h N hn⟩

theorem total (h : x.Contains b) {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h)) :
    ∑ r, mass (x.P b r) ≤ C * ∑ i, mass (F.Part i) :=
  x.total_rows b h hm

variable (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include models in
theorem classified_sum (h : x.Contains b) :
    ∑ r, mass (x.P b r) ≤ 20480 * ∑ i, mass (F.Part i) :=
  x.classified_total models b h

include models outer

theorem height_bounds (r : x.Row b) (h : x.Contains b) :
    height (x.P b r ⧸ x.core b r h) < height (F.Part (x.slot b r)) ∧
      ∀ a, Paid (height (F.Part (x.slot b r))) (x.coordinate b r h a) :=
  ⟨x.upper_drop models outer b r h,x.row_paid models outer b r h⟩

theorem first_child (r : x.Row false) (h : x.Contains false)
    (A : (x.presented false).Side) (ha : x.D ≤ A.group.map x.D.subtype ⊔ F.Total)
    (hne : A.row r ≠ ⊤) (hnt : Nontrivial (A.row r)) :
    A.row r ⊔ x.core false r h = ⊤ ∧ potential (A.row r) + 1/2^15 ≤ F.taskPotential :=
  ⟨x.supplement false r h A ha,x.first_side_classified models outer r h A ha hne hnt⟩

theorem late_child (r : x.Row true) (h : x.Contains true)
    (A : (x.presented true).Side) (ha : x.D ≤ A.group.map x.D.subtype ⊔ F.Total)
    (hn : Nontrivial (A.row r)) :
    potential (A.row r) + 1/32 ≤ F.taskPotential ∨ x.IndependentSupport r h (A.row r) :=
  x.late_side r h models outer A ha hn

omit models outer

open GI.Faithful.Layer GI.Faithful.Linked

variable (s : F.Stage b) (fee : ℕ)

theorem layer (R : Slice j.base)
    (hr : R.group = s.slice.group ⊓ (F.marked b).ker)
    (f : ∀ q : s.Job, q.Reply)
    (hf : ∀ q ∈ (s.solve fee).requests f, q.Good (f q)) :
    values ((s.solve fee).run f) =
      pairedSet R.pairMap j.left.solutions j.right.solutions :=
  s.solve_exact fee f R hr hf

theorem trace (f : ∀ q : s.Job, q.Reply) :
    Tables.Compact (j.degree+j.degree) ((s.solve fee).run f) ∧
    (s.solve fee).localCost f ≤ 4*fee ∧
    (((s.solve fee).requests f).map Frame.Stage.Job.upperCount).sum ≤ 2 ∧
    (((s.solve fee).requests f).map Frame.Stage.Job.rowCount).sum ≤ 1 ∧
    ((s.solve fee).requests f).length ≤ 3 :=
  ⟨s.solve_short fee f,s.solve_price fee f⟩

variable (ht : F.top.ker = F.kernel) (hd : 5 ≤ d)

theorem early_stage (f : ∀ q : (F.earlyStage ht).Job, q.Reply)
    (hf : ∀ q ∈ (F.early ht fee).requests f, q.Good (f q)) :
    j.Good ((F.early ht fee).run f) := F.early_good ht fee f hf

theorem late_stage (f : ∀ q : (F.lateStage ht).Job, q.Reply)
    (hf : ∀ q ∈ (F.latePairs ht hd fee).requests f, q.Good (f q)) :
    let B := F.partSlice (some false)
    IsMulCommutative (F.leftover.group.map B.cover.project) ∧
      (j.single hd).Valid F.leftover ((F.latePairs ht hd fee).run f) ∧
      (j.single hd).ShortList ((F.latePairs ht hd fee).run f) :=
  ⟨F.leftover_abelian,F.latePairs_valid ht hd fee f hf,F.latePairs_short ht hd fee f⟩

theorem upper (B : Slice j.base) (hb : j.cover.denominator ≤ B.group)
    (z : (j.single hd).Pairs) (hz : (j.single hd).Valid B z) :
    (B.upperRequest hb).Good (Frame.upperReply j hd z B) :=
  Frame.valid_upper j hd z B hb hz

theorem doubled (z : GI.GeneratorCoset F.Fiber) :
    (F.originalFrame z).witnessSlice.group = F.copyDenominator F.witnessSlice ∧
    ∀ t, ((F.originalFrame z).partSlice t).group = F.copyDenominator (F.partSlice t) :=
  ⟨F.original_total z,F.original_part z⟩

open GI.Faithful.Inflated

variable {a k v : ℕ} (A : AffineSolver d k) (ha : A.Priced v)
    {c : Rules} {r : GI.Tables.Rates} (R : Frame.Router j a r c)
    (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

theorem complete_layer (g : F.Services ht hd k)
    (hg : ∀ q ∈ (F.layers ht hd A ha fee).requests g, q.Good (g q)) :
    j.Good ((F.layers ht hd A ha fee).run g) :=
  F.layers_good ht hd A ha fee g hg

theorem routed
    (hf : Frame.ValidShort f (F.routed ht hd A ha fee R recursiveCalls))
    (hr : ∀ p ∈ F.visited ht hd A ha fee R recursiveCalls f,
      Frame.ValidShort f (recursiveCalls p) → p.Good ((recursiveCalls p).run f)) :
    j.Good ((F.routed ht hd A ha fee R recursiveCalls).run f) :=
  F.routed_good ht hd A ha fee R recursiveCalls f hf hr

theorem arbitrary_trace :
    let l := F.visited ht hd A ha fee R recursiveCalls f
    Tables.Compact j.degree ((F.routed ht hd A ha fee R recursiveCalls).run f) ∧
      l.length ≤ (7+6*F.taskMass)*2 ∧
      (l.map Frame.Pending.allowance).sum ≤ 2^18*F.taskMass ∧
      (l.map Frame.Pending.equations).sum ≤ 12*F.taskMass ∧
      ∀ p ∈ l, p.Inside :=
  ⟨F.routed_short ht hd A ha fee R recursiveCalls f,F.routed_length ht hd A ha fee R recursiveCalls f,
    F.routed_allowance ht hd A ha fee R recursiveCalls f,F.routed_equations ht hd A ha fee R recursiveCalls f,
    F.visited_inside ht hd A ha fee R recursiveCalls f⟩

include models outer in
theorem ordinary (ord : GI.Simple.ExceptionalOrder.{0} d a) (t : F.Transfer ht hd) :
    t.frame.Exact ∧ t.job.Compact ∧ 0 < t.frame.taskMass ∧
      t.frame.taskLabel.rank < F.taskLabel.rank ∧ F.OrdinaryEdge t.frame a :=
  ⟨t.exact_frame,t.compact,t.positive,t.lower models outer,t.edge ord models outer⟩

theorem budget (p : GI.Bound.Monomial) :
    let n := p.eval (GI.Scales.mk d).F j.measure
    let l := F.visited ht hd A ha n R recursiveCalls f
    (F.routed ht hd A ha n R recursiveCalls).localCost f ≤
      (Frame.Router.work v a r p).eval (GI.Scales.mk d).F j.measure +
        (l.map (fun q => (recursiveCalls q).localCost f)).sum ∧
    ((F.routed ht hd A ha n R recursiveCalls).requests f).length ≤
      (Frame.Router.calls a r).eval (GI.Scales.mk d).P j.measure +
        (l.map (fun q => ((recursiveCalls q).requests f).length)).sum :=
  F.routed_priced ht hd A ha p R recursiveCalls f

#print axioms kernel
#print axioms rows
#print axioms display
#print axioms local_group
#print axioms total
#print axioms height_bounds
#print axioms classified_sum
#print axioms first_child
#print axioms layer
#print axioms trace
#print axioms early_stage
#print axioms late_stage
#print axioms upper
#print axioms late_child
#print axioms doubled
#print axioms complete_layer
#print axioms routed
#print axioms arbitrary_trace
#print axioms ordinary
#print axioms budget

end GI.Verify.HeightRows
