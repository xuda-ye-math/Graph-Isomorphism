import GIMachine.Auxiliary.SingleExponential.Central.Source

/-!
# The subgroup word in a nonzero induction block

Both the permutation word and the lifted matrix word use the same
two positions in the ordered transversal.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Source

variable (s : Source)

abbrev Slot := Fin s.packet.tails.length

abbrev representative (i : s.Slot) := Central.Positions.representative s.packet i

abbrev destination (g : s.q.v.G) (i : s.Slot) := Central.Positions.act s.packet g i

abbrev residual (g : s.q.v.G) (i j : s.Slot) :=
  (s.representative j)⁻¹ * g * s.representative i

theorem at_destination (g : s.q.v.G) (i j : s.Slot) :
    s.residual g i j ∈ s.H ↔ j = s.destination g i :=
  Central.Positions.destination s.packet g i j

abbrev key (x : s.q.E) (i : s.Slot) : s.H := s.positions.key x i

abbrev word (x : s.q.E) (i : s.Slot) := s.positions.step x i

abbrev block (x : s.q.E) (i : s.Slot) := s.positions.block s.result.r x i

theorem word_label (x : s.q.E) (i : s.Slot) :
    (s.key x i).val =
      s.residual (s.q.D.p x) i (s.destination (s.q.D.p x) i) := by
  let j := s.destination (s.q.D.p x) i
  change s.q.D.p ((s.q.sectionAt (s.representative j))⁻¹ * x *
    s.q.sectionAt (s.representative i)) = _
  rw [map_mul,map_mul,map_inv,s.q.label_section,s.q.label_section]

theorem word_matrix (x : s.q.E) (i : s.Slot) :
    s.q.matrix (s.word x i) =
    (s.q.choice.matrix (s.representative (s.destination (s.q.D.p x) i)))⁻¹ *
      s.q.matrix x * s.q.choice.matrix (s.representative i) := by
  let j := s.destination (s.q.D.p x) i
  change s.q.matrix ((s.q.sectionAt (s.representative j))⁻¹ * x *
    s.q.sectionAt (s.representative i)) = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem entry (x : s.q.E) (a b : s.Slot × s.result.r.I) :
    s.representation.ρ x a b =
      if a.1 = s.destination (s.q.D.p x) b.1 then s.block x b.1 a.2 b.2 else 0 := rfl

end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
