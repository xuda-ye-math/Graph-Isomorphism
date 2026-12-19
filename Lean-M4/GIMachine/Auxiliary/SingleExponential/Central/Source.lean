import GIMachine.Auxiliary.SingleExponential.Central.Join
import GIReduce.Auxiliary.SingleExponential.Central.Reduction
import GIReduce.Auxiliary.SingleExponential.Central.Transversal
import GIReduce.Bound.Small.Faithful

/-!
# Starting the prescribed-character computation

The normalized subgroup depends only on the permutation generators.
The forest and the subsequent sift use the numbering of the original
faithful action. The coset bound follows from the inspected splits.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

structure Source where
  q : Input
  l : List q.v.G
  top : listGroup l = ⊤

namespace Source

variable (s : Source)

abbrev instanceOf : Recursion.Instance where
  G := s.q.v.G
  X := Fin s.q.v.n
  π := s.q.v.act
  D := ⟨GI.Faithful.Positions.numbers s.q.v.n,s.q.v.faithful⟩
  T := Set.univ
  ht := fun _ _ _ _ _ _ => Set.mem_univ _
  M := 1
  hM := by decide

theorem degree : s.instanceOf.degree = s.q.v.n := Fintype.card_fin _

abbrev frame := Reduction.result s.instanceOf s.l s.top

abbrev H : Subgroup s.q.v.G := s.frame.K

abbrev cap := 2 ^ (242 * s.q.v.n)

theorem index : s.H.index ≤ s.cap :=
  (Reduction.index s.instanceOf s.l s.top).trans_eq (by rw [s.degree])

theorem series : Forest.Series s.H := Reduction.normalized s.instanceOf s.l s.top

abbrev basis : List s.H := s.frame.localList

theorem generates : listGroup s.basis = ⊤ := s.frame.local_top

abbrev node := Node.initial s.q s.H s.series s.basis s.generates

abbrev result := s.node.solve

abbrev test := s.q.v.D.member s.frame.l

theorem valid (g : s.q.v.G) : s.test g = true ↔ g ∈ s.H :=
  (s.q.v.D.member_iff s.frame.l g).trans (by rw [s.frame.top])

abbrev packet : GI.Auxiliary.Normalization.Packet s.H s.l.length :=
  GI.Auxiliary.Normalization.Packet.build s.H s.test s.valid s.l s.top s.cap s.index

abbrev positions := Central.Positions.transversal s.packet s.q.D s.q.sectionAt s.q.label_section

abbrev representation := s.positions.action s.result.r

abbrev axes : Axes s.representation.I :=
  (Axes.fin s.packet.tails.length).product s.result.a

theorem size : s.axes.size ≤ (2 ^ s.q.v.n) ^ 498 := by
  have h : s.node.rank ≤ 256 * s.q.v.n := s.node.bound
  have h₂ := s.result.bound.trans (Nat.pow_le_pow_right (by decide) h)
  change s.packet.tails.length * s.result.a.size ≤ _
  rw [Axes.size_eq]
  apply (Nat.mul_le_mul (s.packet.count.trans s.index) h₂).trans
  rw [cap,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
