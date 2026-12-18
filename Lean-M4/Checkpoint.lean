import Isomorphism.SingleExponential.Evaluator
import Isomorphism.SingleExponential.Affine.Install
import Isomorphism.SingleExponential.Auxiliary.Double.Pending
import Isomorphism.SingleExponential.Auxiliary.Double.Physical
import Isomorphism.SingleExponential.Auxiliary.Components.Fresh
import Isomorphism.SingleExponential.Auxiliary.Components.Size
import GIMachine.Auxiliary.SingleExponential.Components.Service
import Lean.Util.CollectAxioms

/-!
# M4 handoff, 18 December 2026

Run this file from the package root after building the five libraries.
The two specifications below use the same program. The frontier theorem
is a reduction with explicit arguments. It does not supply those arguments.
The final paper-facing theorem is still open.
-/

set_option autoImplicit false
namespace GI.M4Checkpoint

open GI.EnumerationEvaluator (wire labels)
open GI.RAM.Auxiliary.SingleExponential
open GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large (Solvers Entry)

/-- The desired public conclusion. The program never receives a degree bound. -/
def Conclusion : Prop :=
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)))

/-- This proposition names the open goal. It does not assert it. -/
def Target : Prop := GI.CFSG → Conclusion

/-- The graph interface already has the full evaluator semantics. -/
theorem conclusion_iff : Conclusion ↔ GI.UniformSingleExponentialGI := by
  constructor
  · rintro ⟨p, a, b, bound, _⟩
    refine ⟨p, 1, a, b, Nat.one_pos, ?_⟩
    intro n d G H input hG hH enc
    simpa only [SingleExponentialBudget, one_mul] using bound n d G H input hG hH enc
  · exact UniformSingleExponentialGI.joint

theorem target_iff : Target ↔ (GI.CFSG → GI.UniformSingleExponentialGI) :=
  forall_congr' fun _ => conclusion_iff

/-- The tagged entry type, the forest inspector and the payload estimate
are fixed here. Only the displayed arguments still require implementations. -/
theorem frontier (h : GI.CFSG) {c k : ℕ} {rules : Rules}
    (steps : Components.entries.Steps c)
    (preserves : (Components.entries.contract steps).Preserves Components.entries.space)
    (replay : Adaptive.Restrictor (Components.entries.encoding steps))
    (hk : 42 ≤ k)
    (ordinary : Solvers rules)
    (machine : Entry.Replay k ordinary)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, SingleExponential.Exact.Priced (ordinary d hd)) :
    Conclusion :=
  conclusion_iff.mpr (SingleExponential.of_ordinary_auxiliary h.factors _
    (Double.Realizes.physical (Components.entries.realizes steps preserves
      Components.entries_size replay)) hk ordinary machine correct priced)

/- Useful interfaces to inspect before implementing the next algorithm.
Read the bound variables of each type, including every premise. -/
#check SmallTable.Solver.mk
#check Components.Pending.handles
#check Components.Read.next
#check Components.Read.job
#check Double.Realizes.physical
#check SingleExponential.of_ordinary_auxiliary
#check frontier

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  for name in [``conclusion_iff, ``target_iff, ``frontier] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms frontier

end GI.M4Checkpoint
