import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Chain
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Cost
import GITheory.Vector.Source.Selection.Inner

/-!
# Independent witnesses for computed centralizer chains

Check the execution trace, exact slot counts, actual quotient cost and
surjectivity together. The separate abstract-series test verifies the
greedy choice and normal product without assuming either of them.
-/

namespace GI.Verification.SourceSelectionAudit

open GI.Vector GI.Vector.Affine GI.Vector.Affine.Frame

theorem computed {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : Simple.ExceptionalAut.{0} d a)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    let C := (N.chain h R hs hn).result
    let B := C.packed
    ∃ s : Frame.Selection B,
      Fintype.card s.family.I + s.abelian = B.slots ∧
      B.kept ≤ Fintype.card s.family.I ∧
      B.map.ker.index ≤ abelianCap C.last.child.dimension ^ s.abelian *
        (Fintype.card s.family.I).factorial * 2 ^ (∑ i, s.family.width i) ∧
      ∃ D : Source.Independent C.last.child.action s.family.T,
        ∀ t : ∀ i, s.family.T i, ∃ g, ∀ i, D.f g i = t i := by
  obtain ⟨s⟩ := N.chain_selection h R hs hn
  obtain ⟨D⟩ := s.independent
  refine ⟨s,s.accounting,s.kept,s.fee,D,?_⟩
  intro t
  obtain ⟨g,hg⟩ := D.onto t
  exact ⟨g,congrFun hg⟩

theorem greedy {G I : Type} [Group G] [LinearOrder I] (C : Source.Selection.Series G I)
    (A : Finset I) :
    ∃ S, C.Greedy A S ∧ (C.D S).Normal ∧
      Nonempty (C.D S ≃* ∀ i : S, Fin (C.r i) → C.T i) ∧
      ∀ i ∈ A, C.upper i ⊓ (C.joint S).ker ≤ C.lower i := by
  obtain ⟨S,h⟩ := C.exists_greedy A
  exact ⟨S,h,C.normal S,⟨C.productEquiv h⟩,C.detects h⟩

#print axioms computed
#print axioms greedy
#print axioms Source.Selection.joint
#print axioms Source.Selection.Series.inners_le
#print axioms Frame.Selection.independent
#print axioms Frame.Selection.accounting
#print axioms Frame.SelectionTrace.fee
#print axioms Frame.chain_selection

end GI.Verification.SourceSelectionAudit
