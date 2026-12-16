import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Vector.Homogeneous.Quartic.Split.Wide
import GIReduce.Vector.Homogeneous.Quartic.Split.Delivery

/-!
# Independent checks of the homogeneous split on a permutation cover

The ambient cover need not act faithfully on the denoted module.
The charge, recursive visits, and label changes are checked against
arbitrary callback replies. Validity uses only the actual trace.
-/

namespace GI.Verify.QuarticSplit

open GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Vector.Homogeneous
open GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (many : 2 ≤ Fintype.card I) (base : I) (y : N.VectorPair)

theorem fiber (i k : I) (a : (A.blockFrame S i).Clipped)
    (h : answers a.data = {g | (A.restricted S i).act g (A.left S i y) = A.right S i k y}) :
    answers (A.cell S i k a).data = A.denote ⁻¹' S.table y.source y.target i k ∧
      ∀ b, (A.cell S i k a).data = some b →
        b.generators.length ≤ Nat.card P * Nat.card P :=
  ⟨A.cell_exact S i k y a h,(A.cell S i k a).short⟩

omit [DecidableEq P] [Fintype I] [DecidableEq I] in
theorem matching (a : I → I → N.Clipped) (h : A.ExactCells S y a) :
    Matches (A.onBlocks S) (fun i k => answers (a i k).data) = y.solutions :=
  A.cells_solve S y a h

variable (inc : (vectors R t e).Inclusion X) (aux : (fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (primitive : S.τ.Primitive)
    (edge : Mixed.Edge d (Mixed.factor d e) A.profile (A.attachmentFull S base))
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (fee calls : ℕ) (f : R.ShortAnswers t.rules)

include hn path models est many in
theorem descent (i : I) :
    (A.blockFrame S i).Bounds (vectorSize t j) ∧
      (A.child S i).roots.length ≤ (vectorSize t j)^12 ∧
      Mixed.Reached R e (A.child S i).profile ∧
      (A.child S i).profile.mass < A.profile.mass ∧
      Fintype.card I * (A.child S i).profile.mass = A.profile.mass :=
  ⟨A.blockFrame_bounds S i hn,A.child_roots S i hn,
    path.extend (A.child_edge S i models est many),A.child_drop S i many,A.child_mass S i⟩

theorem ledger :
    let B := Mixed.family R e X
    let a := splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound
      S many primitive base edge probe fee calls
    a.body.localCost f ≤ fee + ((a.visits f).map (fun q => (go q).localCost f)).sum ∧
    (a.body.requests f).length ≤ calls +
      ((a.visits f).map (fun q => ((go q).requests f).length)).sum ∧
    B.Allowance z (a.visits f) ∧
    (a.visits f).length ≤ (probe.visits f).length + (Fintype.card I ^ 2 + 1) := by
  let a := splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound
    S many primitive base edge probe fee calls
  exact ⟨a.localCost f,a.requests f,a.balanced f,
    split_visits inc aux models est N A hn hr path localMass z go hl hm y finish sound
      S many primitive base edge probe fee calls f⟩

theorem valid :
    let B := Mixed.family R e X
    let a := splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound
      S many primitive base edge probe fee calls
    ValidShort f a.body →
    (∀ q ∈ a.visits f, ValidShort f (go q) → B.Good (B.next z q) ((go q).run f)) →
    B.Good z (a.body.run f) :=
  (splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound
    S many primitive base edge probe fee calls).valid f

theorem closed (price : Mixed.Budget t e) (T : Split.Branch A.linear A.top.ker) :
    let B := Mixed.family R e X
    let a := splitCase inc aux models est price N A hn hr path localMass z go hl hm y finish sound T
    a.body.localCost f ≤ localWork t.other j + ((a.visits f).map (fun q => (go q).localCost f)).sum ∧
    (a.body.requests f).length ≤ localCalls t.other j +
      ((a.visits f).map (fun q => ((go q).requests f).length)).sum ∧
    B.Allowance z (a.visits f) ∧
    (a.visits f).length ≤ T.b ^ 2 + 2 ∧
    (ValidShort f a.body →
      (∀ q ∈ a.visits f, ValidShort f (go q) → B.Good (B.next z q) ((go q).run f)) →
      B.Good z (a.body.run f)) := by
  let a := splitCase inc aux models est price N A hn hr path localMass z go hl hm y finish sound T
  exact ⟨a.localCost f,a.requests f,a.balanced f,
    splitCase_visits inc aux models est price N A hn hr path localMass z go hl hm y finish sound T f,
    a.valid f⟩

theorem closed_gate (price : Mixed.Budget t e) (T : Split.Branch A.linear A.top.ker) :
    let B := Mixed.family R e X
    let a := splitCase inc aux models est price N A hn hr path localMass z go hl hm y finish sound T
    ValidShort f a.body →
    (∀ q ∈ a.visits f, ValidShort f (go q) → B.Good (B.next z q) ((go q).run f)) →
    ∃ c : FullAttachment R t e, c.gate ∧
      ∃ h : Label.Step c.profile.label (B.label z), (fullAttachPort aux z c h).child ∈ a.visits f := by
  let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
  have many : 2 ≤ Fintype.card (Fin T.b) := by rw [Fintype.card_fin]; exact T.many
  exact split_delivers inc aux models est N A hn hr path localMass z go hl hm y finish sound T.system
    many T.primitive i (A.wide_edge T i models est (Mixed.factor_pos d e))
    (probeFragment inc models est price A T.system hn path localMass z go hl many i)
    (localWork t.other j) (localCalls t.other j) f

#print axioms Relative.jointCover_onto
#print axioms Relative.joint_allowance
#print axioms Relative.attachmentFull_mass
#print axioms Relative.hits_image
#print axioms Script.counts
#print axioms Branch.Series.SplitLedger.probed
#print axioms Relative.wide_edge
#print axioms splitAction
#print axioms split_delivers
#print axioms splitCase
#print axioms splitCase_visits
#print axioms Script.before_attachment
#print axioms closed_gate
#print axioms closed
#print axioms fiber
#print axioms matching
#print axioms descent
#print axioms ledger
#print axioms valid

end GI.Verify.QuarticSplit
