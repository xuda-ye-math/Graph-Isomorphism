import Isomorphism.Quartic.Affine.Seed.Program

/-!
# Audit of the perfect affine branch

The table generator uses the exact representative and generator
order of the direct orbit implementation. The resulting reply is
shortened on the original cover and has the full affine solution set.
-/

namespace GI.Verification.QuarticAffineSeedAudit

open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.FiniteAlgebra.Transport GI.Quartic.Inflation

variable {i b : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d b)

theorem exact_short (z : Descent.NonprincipalCase i) :
    let r := (Semantic.direct i engine H).run z.x z.h z.hn z.hs z.noOrigin
    answers r.answer = z.x.solutions ∧
      ∀ s, r.answer = some s → s.generators.length ≤ Nat.card z.P * Nat.card z.P := by
  let r := (Semantic.direct i engine H).run z.x z.h z.hn z.hs z.noOrigin
  exact ⟨r.correct,r.short⟩

#print axioms Seed.matching
#print axioms Seed.grid_word
#print axioms Seed.factorMap
#print axioms Seed.Input.factorGens
#print axioms Seed.Input.reps
#print axioms Seed.Input.index
#print axioms Seed.Input.route
#print axioms Seed.Input.coordinates
#print axioms Seed.Input.action
#print axioms Seed.Input.localGens
#print axioms Seed.Input.localImages
#print axioms Seed.Input.sourceTest
#print axioms Seed.Input.targetTest
#print axioms Seed.Input.cell
#print axioms Seed.Input.allowed
#print axioms Seed.Input.regular
#print axioms Seed.Input.natural
#print axioms Seed.Input.prepare
#print axioms Seed.query
#print axioms Seed.concrete
#print axioms Seed.classified
#print axioms Seed.nonprincipal
#print axioms Seed.program
#print axioms PerfectCase.ordered_regular
#print axioms PerfectCase.no_positions
#print axioms exact_short

end GI.Verification.QuarticAffineSeedAudit
