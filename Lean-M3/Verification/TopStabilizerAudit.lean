import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Plan
import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Roster

/-!
# Audit of label stabilizers and ordinary completion

The first test reads off the original vector equation, including a
zero source, from the scalar correction on an arbitrary coordinate.
The second test requires actual geometric models only on the reached
frames. An arbitrary auxiliary service is a separate input throughout.
-/

namespace GI.Verification.TopStabilizerAudit

open GI.Bound GI.Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion

section Coordinate

variable {p d k n b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {E V : Type} [Field E] [DecidableEq E] [Finite E] [Algebra (ZMod p) E]
    [AddCommGroup V] [Module E V] (A : C.Action i E V)
    (e : Module.Basis (Fin n) E V) (B : Module.Basis (Fin k) (ZMod p) E)
    (x : N.VectorPair)

theorem scalar (r : Dispatch.Result (A.lines (A.π x.source) (A.π x.target)) 0 b)
    (hg : GammaHat d N.G) :
    let z := A.entry e B x hg r
    (∀ g, g ∈ answers z.reply ↔ A.π (N.action.act g.val x.source) = A.π x.target) ∧
      (∀ u, z.reply = some u → u.generators.length ≤ Fintype.card P ^ 2) ∧
      z.work ≤ b + n + (k+1)^30 := by
  intro z
  refine ⟨fun g => ?_,z.short,z.bound⟩
  rw [z.exact,A.fixed_iff,A.equiv]

end Coordinate

variable {d a b R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {c q : Rules} {r : Rates} {u : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (main : GI.CFSG.Factors)
    (aux : SpanService) (power : ℕ) (M : Ticket.Models F hd c.index aut R u)
    (f : Active.Answers F hd q c.index)

theorem completion :
    let t := Labels.run he s e h aut (Ticket.useModels main aux power M)
    ((∀ y ∈ t.requests f, y.Good (f y)) → j.Good (t.run f)) ∧
      ((t.requests f).map Active.order).prod ≤ Nat.card F.project.range ∧
      ((t.requests f).map Active.weight).sum * (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
        Nat.log 2 (Nat.card F.project.range) ∧
      t.localCost f ≤ (Labels.work a b e r (Ticket.planPrice u power)).eval
        (Scales.mk d).F j.measure ∧
      (t.requests f).length ≤ (Labels.visits a r).eval (Scales.mk d).P j.measure := by
  let A := Ticket.useModels main aux power M
  exact ⟨Labels.correct he s e h aut A f,Labels.product he s e h aut A f,
    Labels.count he s e h aut A f,Labels.priced he s e h aut A f⟩

#print axioms scalar
#print axioms completion
#print axioms TopPrincipal.principal_good
#print axioms TopPrincipal.principal_short
#print axioms Chart.compatible
#print axioms Chart.Action.RosterData.ambient_length
#print axioms Chart.Action.RosterData.build
#print axioms Chart.Action.Formal.compute
#print axioms Chart.Action.Formal.kernel_bound
#print axioms GI.Position.Batches.Mixed.Node.execute
#print axioms Ticket.lineSolve
#print axioms Ticket.mixed_tariff
#print axioms Ticket.localCell
#print axioms Ticket.useModels

end GI.Verification.TopStabilizerAudit
