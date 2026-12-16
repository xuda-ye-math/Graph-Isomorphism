import Isomorphism.Quartic.Affine.Nonprincipal.Result
import GIMachine.Quartic.Affine.Nonprincipal.Embedding
import GIMachine.Quartic.Affine.Nonprincipal.Window
import GIMachine.Quartic.Affine.Seed.Labels

/-!
# Audit of the nonprincipal affine RAM branch

The first visible section requires no external solver. A full
nonprincipal procedure uses only a perfect-section routine. Its
generator list is the actual list returned by that chosen procedure.
-/

namespace GI.Verify.QuarticAffineNonprincipal

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.QuarticProjection GI.RAM.Formula

variable {i : ℕ}

theorem exact_result (s : Semantic i) (z : NonprincipalCase i) :
    let r := s.run z.x z.h z.hn z.hs z.noOrigin
    answers r.answer = z.x.solutions ∧
      ∀ b, r.answer = some b → b.generators.length ≤ z.m * z.m := by
  let r := s.run z.x z.h z.hn z.hs z.noOrigin
  refine ⟨r.correct,?_⟩
  intro b hb
  have ht := r.short b hb
  rwa [Nat.card_eq_fintype_card,z.view.size] at ht

theorem linked (s : Semantic i) (h : s.backend.routine) (k : ℕ) :
    ∃ (p : Program) (f : ℕ → ℕ), Poly f ∧
      ∀ (z : NonprincipalCase i) n, z.cap ≤ n → z.input.length ≤ n →
        ∀ σ : State, σ.reg 26 = Codec.nat.put z.d → Clean k σ →
          RunsTo p (σ.set 0 z.input)
            (σ.set 0 (Solvable.reply z.u (s.run z.x z.h z.hn z.hs z.noOrigin).answer))
            (f n) :=
  Routine.run (Semantic.solve h) k

#print axioms Nonprincipal.climb_word
#print axioms Nonprincipal.byTranslations
#print axioms Nonprincipal.first
#print axioms Nonprincipal.charge_bound
#print axioms Seed.Input.window
#print axioms Seed.Input.order_test
#print axioms Seed.Input.smallEmbedding
#print axioms Backend.solve
#print axioms Nonprincipal.nonprincipal
#print axioms Semantic.solve
#print axioms exact_result
#print axioms linked

end GI.Verify.QuarticAffineNonprincipal
