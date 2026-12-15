import Isomorphism.Quartic.Affine.Descent.Result

/-!
# Audit of the affine quotient interpreter

The statement fixes the original action, the input packet, the same
semantic solver, and the ordinary linked output program. The shortness
bound applies to the homogeneous generators of every returned coset.
-/

namespace GI.Verify.QuarticAffineDescent

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.QuarticProjection

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem ordered (z : Positive i) :
    let r := (D z.d).run z.x z.h z.hn
    GI.RAM.First.Quartic.LabelStack.Trace (program D z.d z.cap) (Descent.width z.cap)
      (fresh (Codec.nat.put z.N ++ packet z.u z.x)) (Solvable.reply z.u r.reply.answer) []
      (3*r.nodes) ∧ 3*r.nodes ≤ 6*z.cap^6 ∧
    answers r.reply.answer = z.x.solutions ∧
    ∀ b, r.reply.answer = some b → b.generators.length ≤ z.m*z.m := by
  let r := (D z.d).run z.x z.h z.hn
  refine ⟨recursion D z.hd z.M z.x z.h z.hn z.u z.view,z.moves_bound D,r.reply.correct,?_⟩
  intro b hb
  have short := r.reply.short b hb
  rwa [Nat.card_eq_fintype_card,z.view.size] at short

theorem linked (select : Selects D) (simple : Descent.Simple D) (k : ℕ) :
    ∃ (p : Program) (C b : ℕ), ∀ (z : Problem i) (h : Inflated.AffineInput z.M i z.N)
      (s : State), s.reg 26 = Codec.nat.put z.d → Clean k s →
      RunsTo p (s.set 0 (Codec.nat.put z.N ++ packet z.u z.x))
        (s.set 0 (Solvable.reply z.u ((D z.d).solver.run z.N z.x h).1.answer))
        (C * (GI.Quartic.Inflation.capacity z.d i z.N)^b) := by
  let S := solver D select simple k
  exact ⟨S.code,S.C,S.b,S.run⟩

#print axioms Upper.transform
#print axioms Residual.transform
#print axioms Restore.transform
#print axioms Root.zero_eq
#print axioms Positive.trace
#print axioms Effective.compile
#print axioms Descent.exists_solver
#print axioms ordered
#print axioms linked

end GI.Verify.QuarticAffineDescent
