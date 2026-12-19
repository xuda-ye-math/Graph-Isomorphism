import GIMachine.Auxiliary.SingleExponential.Central.Path

/-!
# Uniform storage for the return computation

A reply consists of its native dimension and the generator labels in
order. The bound on the small representation, tensored over all
previous positions, uses one copy of the original mass budget.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Labels

namespace Input

variable (q : Input)

abbrev upper := (2 ^ q.v.n) ^ 256

abbrev width := q.upper * q.K.k

abbrev tagRoom := 2 * (q.x.liftSpace q.positive).opCap + 1 +
  capacity q.K.p q.width q.width

abbrev room := 2 * q.upper + 1 + q.v.n ^ 2 * (2 * q.tagRoom + 1)

end Input

namespace Node.Reply

variable {p : Node} (r : p.Reply)

abbrev packet := pair (ones r.a.size) (r.table.model.tags p.s)

theorem size_le : r.a.size ≤ p.q.upper := by
  rw [Axes.size_eq]
  apply r.bound.trans
  rw [Input.upper,← pow_mul,Nat.mul_comm p.q.v.n,← p.degree]
  exact Nat.pow_le_pow_right (by decide) p.bound

private theorem capacity_le {p n m : ℕ} (h : n ≤ m) :
    capacity p n n ≤ capacity p m m := by
  unfold Elimination.capacity
  exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul h
    (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)))

theorem tag_le : r.table.model.cap ≤ p.q.tagRoom :=
  Nat.add_le_add_left (capacity_le (Nat.mul_le_mul_right p.q.K.k r.size_le)) _

theorem packet_length : r.packet.length ≤ p.q.room := by
  have hs := p.short
  rw [p.degree] at hs
  rw [packet,pair_length,ones_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ r.size_le) _)
    ((r.table.model.tags_bound p.s).trans (Nat.mul_le_mul hs
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ r.tag_le) _)))

end Node.Reply

namespace Node

variable (p : Node)

abbrev result := p.solve.packet

theorem packet_bound (n : ℕ) : (p.path n).result.length ≤ p.q.room := by
  have h := (p.path n).solve.packet_length
  rwa [p.path_input] at h

end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
