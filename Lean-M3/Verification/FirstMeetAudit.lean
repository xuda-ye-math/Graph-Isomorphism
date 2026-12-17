import Isomorphism.First.Caller.Meet.Realization

/-!
# A single meet program for all table rates

The chosen code tree and both constants precede the rate vector,
the ambient table, the answer function and the compact operands.
Each proof checks the exact list of named requests.
-/

namespace GI.Verification.FirstMeetAudit

open Graph Graph.FirstPlans.Frame Graph.FirstPlans.Frame.Orbits GI.RAM GI.Tables

theorem uniform (deg k : ℕ) (hk : deg+5 ≤ k) :
    ∃ p : Block, ∃ A e : ℕ, ∀ (r : Rates) (d : ℕ) (hd : 5 ≤ d) (w : Payload)
      (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (f : w.FirstReplies h hf r), (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
      ∀ a b : Tables.Answer w.baseGroup, Compact w.p a → Compact w.p b →
        let D := Pair.meet (w.firstBase h hf) ((by decide : 1 ≤ 5).trans hd) r (w.firstTable h hf) a b
        ∀ s, Ready w h hf deg s → s.reg 0 = wire w h hf a ++ wire w h hf b →
          ∃ n, Block.Eval (Resolve.rawPort k w h hf f) p s
            (s.set 0 (wire w h hf (D.run f))) n (D.requests f) ∧
            n ≤ A * (cost w h hf f D)^e := by
  let E := First.Meet.engine deg
  obtain ⟨A,e,price⟩ := E.price_bound
  refine ⟨E.code,A,e,?_⟩
  intro r d hd w h hf f valid x y hx hy D s hs hw
  have run := Meet.execute E hk ((by decide : 1 ≤ 5).trans hd) f valid x y hx hy
    (hs.set (.inl rfl) []) (Meet.space hs)
  dsimp only at run
  rw [State.set_set,State.set_set,s.set_eq hw] at run
  obtain ⟨m,exec,bound⟩ := run
  exact ⟨m,exec,bound.trans (price _ (by unfold cost; omega))⟩

#print axioms uniform
#print axioms Meet.build
#print axioms Meet.raw_eq
#print axioms First.Meet.extends_padded
#print axioms First.Meet.ask_exact
#print axioms First.Meet.recover_exact
#print axioms First.Meet.compact_exact

end GI.Verification.FirstMeetAudit
