import GITheory.Bound.SingleExponential.Tree
import GIMachine.Window.SingleExponential.Price
import Isomorphism.SingleExponential.Affine.Install
import Lean.Util.CollectAxioms

/-!
# The physical graph assembly and the remaining services

The graph program can use a given ordinary replay and a bounded affine
implementation. Both programs are fixed before the degree is read. This
test keeps those inputs explicit. Only the final graph theorem may dispense
with them. Checking the prices separately prevents a work allowance from
becoming a branching allowance.
-/

set_option autoImplicit false
namespace GI.Verification.SingleExponentialAssembly

open GI.SingleExponential
open GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large (Solvers Entry)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (Solver)

example (d : ℕ) : workScale d = 2 ^ d := rfl

example (p : Bound.Prices) (d N : ℕ) :
    limits p d N =
      (⟨p.work.eval (2 ^ d) N, p.calls.eval (2 ^ (Nat.clog 2 (d+2) ^ 2)) N,
        p.bits.eval (2 ^ (Nat.clog 2 (d+2) ^ 2)) N⟩ : Query.Limits) := rfl

example (d : ℕ) (hd : 2 ≤ d) : requestScale d ≤ (2 ^ d) ^ 64 :=
  request_le_work_pow hd

example : workScale 5 < requestScale 5 := by
  change 2 ^ 5 < 2 ^ (Nat.clog 2 7 ^ 2)
  decide

example (N d : ℕ) (h : 0 < N) :
    2 ^ (d + 2 + Nat.clog 2 N) ≤ 8 * 2 ^ d * N := inflated_work d h

example {d a b e k : ℕ} {t : Faithful.Tree}
    (h : t.Branches (requestScale d) a b) (hl : t.Local ((2 ^ d) ^ e) k) :
    t.cost ≤ 1 * 2 ^ (e * d) * (t.degree + 2) ^ (k + 1 + 4 * (2 * (a + b))) :=
  tree_cost h hl

example {d : ℕ} {c : Rules} (A : Ordinary.Exact.Solver c d) :
    SingleExponential.Exact.Priced A ↔
    ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
      Query.Within (fun z => z.val.measure) f (A.expand j F he)
        (limits c.prices d j.measure) := Iff.rfl

-- The classifier provides only the factor condition. Explanation of how
-- to construct the two remaining inputs belongs to their own audits.
example (h : CFSG) {k : ℕ} {c : Rules}
    (D : ∀ d, Inflated.AffineSolver d c.index) (M : Solver (k+6) c.index D)
    (hk : 42 ≤ k) (A : Solvers c) (Q : Entry.Replay k A)
    (ha : ∀ d hd, (A d hd).Correct)
    (work : ∀ d hd, SingleExponential.Exact.Priced (A d hd)) :
    UniformSingleExponentialGI :=
  of_ordinary_affine h.factors D M hk A Q ha work

section

open GI.RAM.Auxiliary.SingleExponential (Physical)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (procedures solver response)
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.SingleExponential.Inflation (capacity)

example (d i N : ℕ) : capacity d i N = (2 ^ d * N ^ 26) ^ (i + 5) := rfl

-- The same program, coefficient and exponent handle every instance. The
-- input is written to register zero, with the exact output in that register.
example (h : CFSG) (aux : RAM.Auxiliary.SingleExponential.Solver)
    (hp : Physical aux) (i k : ℕ) :
    ∃ (p : RAM.Program) (C b : ℕ), ∀ (z : Problem i)
      (hf : Inflated.AffineInput z.M i z.N) (s : RAM.State),
      s.reg 26 = Codec.nat.put z.d →
      (∀ j, (1 ≤ j ∧ j ≤ 25) ∨ 33 + k ≤ j → s.reg j = []) →
      RAM.RunsTo p (s.set 0 z.input)
        (s.set 0 (response (fun d => (procedures h.factors i aux d).solver) z hf))
        (C * ((2 ^ z.d * z.N ^ 26) ^ (i + 5)) ^ b) := by
  let M := solver h.factors i aux k hp
  exact ⟨M.code, M.C, M.b, M.run⟩

-- Both affine branches use this single solver. The assembly does not
-- require an independent affine oracle after the span solver is supplied.
example (h : CFSG) {k : ℕ} {c : Rules} (aux : RAM.Auxiliary.SingleExponential.Solver)
    (hp : Physical aux) (hk : 42 ≤ k) (A : Solvers c) (Q : Entry.Replay k A)
    (ha : ∀ d hd, (A d hd).Correct)
    (work : ∀ d hd, SingleExponential.Exact.Priced (A d hd)) :
    UniformSingleExponentialGI :=
  of_ordinary_auxiliary h.factors aux hp hk A Q ha work

end

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [`GI.SingleExponential.request_le_work_pow,
      `GI.SingleExponential.fixed_log_price, `GI.SingleExponential.affordable_scan,
      `GI.SingleExponential.inflated_work, `GI.SingleExponential.tree_cost,
      `GI.SingleExponential.combined_work, `GI.SingleExponential.within_substitute, `GI.SingleExponential.total_work,
      `GI.RAM.SingleExponentialWindow.small_scaled,
      `GI.SingleExponential.Table.reduction_metered, `GI.SingleExponential.Table.caller,
      `GI.SingleExponential.Inflation.projection_priced,
      `GI.SingleExponential.installed, `GI.SingleExponential.of_ordinary_affine,
      `GI.RAM.First.Quartic.Inflation.Affine.Merged.via_auxiliary,
      `GI.RAM.First.Quartic.Inflation.Affine.Seed.singleExponentialConcrete,
      `GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine.solver,
      `GI.SingleExponential.of_ordinary_auxiliary] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms GI.RAM.SingleExponentialWindow.small_scaled
#print axioms GI.SingleExponential.Table.caller
#print axioms GI.SingleExponential.installed
#print axioms GI.SingleExponential.of_ordinary_affine
#print axioms GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine.solver
#print axioms GI.SingleExponential.of_ordinary_auxiliary

end GI.Verification.SingleExponentialAssembly
