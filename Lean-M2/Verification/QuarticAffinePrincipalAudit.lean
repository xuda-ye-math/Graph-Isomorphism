import Isomorphism.Quartic.Affine.Principal.Result

/-!
# Audit of the principal affine branch

The two finite loops below are the same algorithms used by the
mathematical chain. The last theorem joins the ordered RAM answer,
the transporter equation and the structural request bound. The local
advancing procedures and the terminal algorithm remain explicit inputs.
-/

namespace GI.Verify.QuarticAffinePrincipal

open GI.Faithful GI.Vector.Affine GI.Tables GI.Faithful.Inflated
open GI.RAM GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

variable {a i b : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

theorem traversal (z : Leaf i) :
    let R := z.d+2+Nat.clog 2 z.N
    (Collect.step (H z.d) z.hs z.hn)^[2*z.M.dimension^2] (Collect.State.start z.M a R) =
      .back .empty (Frame.assemble z.hs z.hn (H z.d) R).result :=
  Collect.complete (H z.d) z.hs z.hn _

theorem terminal (z : Leaf i) :
    let R := z.d+2+Nat.clog 2 z.N
    let r := (Chain.update (H z.d) R)^[z.M.dimension]
      (Frame.Restriction.refl z.M z.hs z.hn)
    ∃ w : r.child.Packing r.child.initial a R,
      (Frame.assemble r.simple r.positive (H z.d) R).result = .packed w ∧
      (z.M.chain (H z.d) R z.hs z.hn).result = ⟨r,w⟩ :=
  Chain.chain_eq (H z.d) _ z.hs z.hn

theorem ordered (T : Ending a i) (adv : Advances i H) (join : Assembles)
    (run : T.Runs) (price : T.Priced b) (k : ℕ) :
    ∃ (p : Program) (f : ℕ → ℕ), Formula.Poly f ∧
    ∀ (z : LinearCase i) n, z.cap ≤ n → z.packet.length ≤ n →
      ∀ s : State, s.reg 26 = Codec.nat.put z.d → Clean k s →
      let y := (T.solver H z.d).run z.M z.h z.hn z.hs z.v z.w
      RunsTo p (s.set 0 z.packet) (s.set 0 (Solvable.reply z.u y.answer)) (f n) ∧
      answers y.answer = {g | z.M.action.act g z.v = z.w} ∧
      y.charge ≤ projectedCap z.d z.N ^ (max Price.buildPower b + 1) := by
  obtain ⟨p,f,hf,h⟩ := Routine.run (T.runs H adv join run) k
  refine ⟨p,f,hf,?_⟩
  intro z n hn hx s hd hs
  let y := (T.solver H z.d).run z.M z.h z.hn z.hs z.v z.w
  exact ⟨h z n hn hx s hd hs,y.exact,T.priced H price z.d z.M z.h z.hn z.hs z.v z.w⟩

#print axioms Principal.belowAtom
#print axioms Principal.inside
#print axioms Principal.scalar_num
#print axioms Principal.Cursor.found
#print axioms Principal.Cursor.layer
#print axioms Principal.search
#print axioms Principal.field_record
#print axioms Principal.Recorded.comp
#print axioms Principal.Collect.dispatch_step
#print axioms Principal.Collect.traverse
#print axioms Principal.Chain.traverses
#print axioms Principal.Chain.builds
#print axioms Principal.Ending.runs
#print axioms Principal.Ending.priced
#print axioms Principal.runs_standard
#print axioms traversal
#print axioms terminal
#print axioms ordered

end GI.Verify.QuarticAffinePrincipal
