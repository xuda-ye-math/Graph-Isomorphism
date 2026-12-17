import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Shared

/-!
# Assembly audit for the concrete graph program

Choose all local programs before reading the two graph presentations.
The two ordinary calls share the same source. The answer and exact
execution are fixed before choosing the public degree or the multiplier
in the polynomial window.
-/

namespace GI.Verification.QuarticAssemblyAudit

open GI.Quartic GI.Faithful.Ordinary
open GI.Graph.FirstPlans.Alternative.Promoted (shortCompiler)

private theorem negative {n : ℕ} {G H : SimpleGraph (Fin n)} {a}
    (h : Correct G H a) : a = none ↔ ¬ Nonempty (G ≃g H) := by
  cases a with
  | none => exact iff_of_true rfl h
  | some σ => exact iff_of_false (by simp) (fun hn => hn ⟨isoOfCorrect h⟩)

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors)
    (A : ∀ d (hd : 5 ≤ d), Frame.Quartic.Active
      (Frame.Quartic.Model.plan base k) (Frame.Quartic.Model.width base k) hd k)
    (e : ℕ) (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)

include hm

theorem blocks (F : Large.FirstBlock m (Model.first main A e))
    (R : Large.SecondBlock m (Model.second main A e)) :
    let code := Table.preparedProgram m r X.code (Large.blocks m F.code R.code)
    ∃ C a b : ℕ, 0 < C ∧ ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      Answers code G H w (C * 2 ^ (a * d ^ 4) * (n + 2) ^ b) := by
  obtain ⟨C, a, b, hC, run, _⟩ := Model.window main A e hm X F R
  exact ⟨C, a, b, hC, run⟩

theorem shared (C : Large.ShortBlock m (Model.solvers main A))
    (B : Large.TopProgram m (Model.projections main base k e)) :
    Model.HasWindow (Table.preparedProgram m r X.code (Large.blocks m
      (C.code.substitute (Large.ShortBlock.call shortCompiler m))
      (C.code.substitute (Large.Whole.localCode m B.code)))) :=
  Model.shared_window main A e hm X C B

theorem replay (Q : Large.Replay m (Model.solvers main A))
    (B : Large.TopProgram m (Model.projections main base k e)) :
    let body := Large.Replay.block m Q.code
    let p := Table.preparedProgram m r X.code (Large.blocks m
      (body.substitute (Large.ShortBlock.call shortCompiler m))
      (body.substitute (Large.Whole.localCode m B.code)))
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (u v : Rows n), Presents u G → Presents v H →
      ∃ ans ticks out, Correct G H ans ∧ (ans = none ↔ ¬ Nonempty (G ≃g H)) ∧
        (∀ fuel, ticks ≤ fuel →
          RAM.run fuel ⟨[p], RAM.State.initial (encodeInput u v)⟩ = some (ticks, out)) ∧
        (Codec.answer n).decode (out.reg 1) = some ans ∧
        ∀ d, DegreeBound G d → DegreeBound H d →
          let cost := (encodeInput u v).length + ticks + (out.reg 1).length
          cost ≤ C * 2 ^ (a * d ^ 4) * (n + 2) ^ b ∧
          ∀ K : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
            cost ≤ C * (n + 2) ^ (2 * (a * K) + b) := by
  obtain ⟨C, a, b, hC, bound⟩ := (Model.replay_window main A e hm X Q B).execution
  refine ⟨C, a, b, hC, ?_⟩
  intro n G H u v hu hv
  obtain ⟨ans, ticks, out, good, run, output, cost⟩ := bound n G H u v hu hv
  exact ⟨ans, ticks, out, good, negative good, run.run_eq, by rw [output, Codec.decode_put], cost⟩

#print axioms blocks
#print axioms shared
#print axioms replay
#print axioms GI.Quartic.Model.uniform
#print axioms GI.Quartic.Model.uniform_of_short
#print axioms GI.Quartic.Model.uniform_of_replay
#print axioms GI.Quartic.Model.fixed_replay
#print axioms GI.Quartic.Model.HasWindow.execution
#print axioms GI.Quartic.Model.HasWindow.polynomial

end GI.Verification.QuarticAssemblyAudit
