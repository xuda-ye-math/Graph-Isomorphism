import Isomorphism.LogSquared.Words
import Isomorphism.Recovery.Batch
import GITheory.Graph.Recovery.Cosets
import GIReduce.Bound.LogSquared.String

/-!
# Tests of the full answer and the scope of the call estimate

A negative cross comparison must not make either list optional. The test
uses the literal subgroup conditions and also checks both coset directions.
The final cost check retains the missing solver hypothesis explicitly.
-/

set_option autoImplicit false

namespace GI.Verification.LogSquaredRecovery

open GI.Recovery

theorem negative {n : ℕ} {G H : SimpleGraph (Fin n)}
    (a : Replies G) (b : Replies H) (no : ¬ Nonempty (G ≃g H)) :
    let l := recover a
    let r := recover b
    l.length ≤ n*n ∧ r.length ≤ n*n ∧
    (∀ p : Equiv.Perm (Fin n), p ∈ Subgroup.closure {g | g ∈ l} ↔
      ∀ i j, G.Adj i j ↔ G.Adj (p i) (p j)) ∧
    (∀ p : Equiv.Perm (Fin n), p ∈ Subgroup.closure {g | g ∈ r} ↔
      ∀ i j, H.Adj i j ↔ H.Adj (p i) (p j)) ∧
    LogSquared.rawReply G H (false :: (LogSquared.generators l ++ LogSquared.generators r)) := by
  have ok := recover_full (p := none) no a b
  exact ⟨collect_length _, collect_length _, ok.2.1.2, ok.2.2.2,
    (LogSquared.raw_iff _ _ _).mpr ⟨_,rfl,ok⟩⟩

theorem positive {n : ℕ} {G H : SimpleGraph (Fin n)}
    (a : Replies G) (b : Replies H) (p q : Equiv.Perm (Fin n))
    (h : ∀ i j, G.Adj i j ↔ H.Adj (p i) (p j)) :
    (∃ g ∈ Subgroup.closure {g | g ∈ recover a}, q = p * g) ↔
    (∃ g ∈ Subgroup.closure {g | g ∈ recover b}, q = g * p) := by
  have ok := recover_full (p := some p) h a b
  exact (source_coset ok q).symm.trans (target_coset ok q)

theorem call_estimate {p : RAM.Program} {a b : ℕ}
    (solve : ∀ k e (A B : SimpleGraph (Fin k)) w, DegreeBound A e → DegreeBound B e →
      GraphEncoding A B w → Answers p A B w (2^(a * Nat.clog 2 (e+2)^2) * (k+2)^b))
    {n d : ℕ} (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (hr : Presents r G) (hs : Presents s H) (hg : DegreeBound G d) (hh : DegreeBound H d) :
    ∃ t z, (1+2*n*n)*t ≤ 2^((9*a) * Nat.clog 2 (d+2)^2) * (n+2)^(3*b+3) ∧
      Batch p G H r s t z ∧ FullCorrect G H z :=
  logSquared_batch (a := a) (b := b) solve hr hs hg hh

#print axioms negative
#print axioms positive
#print axioms call_estimate
#print axioms GI.fullAnswers_iff
#print axioms GI.fullReply_zero
#print axioms GI.fullReply_no_suffix
#print axioms GI.FullCorrect.length_bound
#print axioms GI.LogSquared.pointwise_iff
#print axioms GI.LogSquared.joint
#print axioms GI.Recovery.Gadget.marked_iff
#print axioms GI.Recovery.Gadget.read_index
#print axioms GI.Recovery.Gadget.numbered_degree
#print axioms GI.Recovery.Gadget.query_degree
#print axioms GI.Recovery.recover_full
#print axioms GI.LogSquaredBudget.internal
#print axioms GI.LogSquaredBudget.single_batch
#print axioms GI.LogSquaredBudget.direct_search
#print axioms GI.Faithful.Window.square_direct

end GI.Verification.LogSquaredRecovery
