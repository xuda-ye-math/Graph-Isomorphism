import Isomorphism.Quartic.Graph.Blocks
import Isomorphism.Quartic.Graph.Paired

/-!
# Checking the quartic graph compilation boundary

Expand the exact graph program with the two remaining synchronous blocks,
then expose the bit charge and the positive and negative answer paths.
Check the alternative order-zero branch with the same degree exponent.
-/

namespace GI.Verification.QuarticGraphAudit

open GI.Graph.FirstPlans.Frame GI.Graph.Rooted GI.Quartic

example (r : Tables.Rates) {k : ℕ} (hk : 65 ≤ k)
    (X : Layers.AdjustedBlock 40 k (Table.primitive r))
    {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}
    (E : Large.Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced) :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits), DegreeBound G d →
        DegreeBound H d → GraphEncoding G H w →
        ∃ (out : Bits) (ans : Option (Equiv.Perm (Fin n))),
          (∃ (t : ℕ) (final : RAM.State), RAM.Halts
            ⟨[Table.blocksProgram k X.code E.code], RAM.State.initial w⟩ t final ∧
            final.reg 1 = out ∧ w.length + t + out.length ≤ C * 2 ^ (a * d ^ 4) * (n + 2) ^ b) ∧
          (Codec.answer n).decode out = some ans ∧
          (match ans with
           | none => ¬ Nonempty (G ≃g H)
           | some f => ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
  obtain ⟨pos, run, _⟩ := Table.blocks_bound hk (Table.primitive_correct r)
    (Tables.Fixed.Quartic.prices r) (Table.reduction_metered r) X E e correct priced
  let A := Table.linked hk (Table.primitive_correct r)
    (Tables.Fixed.Quartic.prices r) (Table.reduction_metered r) X
    (E.intersections e correct priced)
  refine ⟨_, A.a, Graph.Controller.publicExponent (exponent (deg := 40) le_rfl) A.b, pos, ?_⟩
  intro n d G H w hG hH hw
  obtain ⟨out, ans, budget, decode, valid⟩ := run n d G H w hG hH hw
  refine ⟨out, ans, budget, decode, ?_⟩
  cases ans <;> exact valid

example (I : Quartic.StringImplementation (channel 40 le_rfl)) :
    ∃ C b : ℕ, ∀ n d, OnOrder
      (RAM.withEmpty (Quartic.graphProgram 40 (engine le_rfl).body I.program))
      n d (C * 2 ^ (I.a * d ^ 4) * (n + 2) ^ b) :=
  ⟨_, _, Quartic.Rooted.wrapped le_rfl I⟩

#print axioms GI.Quartic.StringImplementation.invocation
#print axioms GI.Quartic.PayloadImplementation.realizes
#print axioms GI.Quartic.GraphCost.fees
#print axioms GI.Quartic.GraphCost.combined
#print axioms GI.Quartic.withEmpty_bound
#print axioms GI.Quartic.uniform_iff_positive_rows
#print axioms GI.Quartic.Rooted.measured
#print axioms GI.Quartic.Rooted.linked
#print axioms GI.Quartic.Rooted.wrapped
#print axioms GI.Quartic.Rooted.uniform
#print axioms GI.Quartic.payload_bound
#print axioms GI.Quartic.uniform_of_payload
#print axioms GI.Quartic.uniform_of_packet
#print axioms GI.QuarticBudget.dominates
#print axioms GI.QuarticBudget.overhead
#print axioms GI.Quartic.PayloadImplementation.of_simulation
#print axioms GI.Quartic.Table.question_correct
#print axioms GI.Quartic.Table.question_cost
#print axioms GI.Quartic.Table.question_fee
#print axioms GI.Quartic.Table.question_price
#print axioms GI.Quartic.Table.metered_of_rates
#print axioms GI.Quartic.Table.execute_correct
#print axioms GI.Quartic.Table.execute_cost
#print axioms GI.Quartic.Table.execute_price
#print axioms GI.Quartic.Table.packet_correct
#print axioms GI.Quartic.Table.packet_compressed
#print axioms GI.Quartic.Table.packet_price
#print axioms GI.Quartic.Table.packet_budget
#print axioms GI.Quartic.Table.first_correct
#print axioms GI.Quartic.Table.first_question_fee
#print axioms GI.Quartic.Table.first_price
#print axioms GI.Quartic.Table.first_budget
#print axioms GI.Quartic.Table.reprice_program
#print axioms GI.Quartic.Table.reprice_metered
#print axioms GI.Quartic.Table.primitive_correct
#print axioms GI.Quartic.Table.reduction_correct
#print axioms GI.Quartic.Table.reduction_metered
#print axioms GI.Quartic.Table.Intersections.polynomial
#print axioms GI.Quartic.Table.payload
#print axioms GI.Quartic.Table.rooted
#print axioms GI.Quartic.Table.service_program
#print axioms GI.Quartic.Table.projected_bound
#print axioms GI.Quartic.Table.uniform_of_projected
#print axioms GI.Quartic.Table.levels_code
#print axioms GI.Quartic.Table.raw_code
#print axioms GI.Quartic.Table.kernel_code
#print axioms GI.Quartic.Table.linked_program
#print axioms GI.Quartic.Table.blocks_bound
#print axioms GI.Quartic.Table.uniform_of_blocks

end GI.Verification.QuarticGraphAudit
