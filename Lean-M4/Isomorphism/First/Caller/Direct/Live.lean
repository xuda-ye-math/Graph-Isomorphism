import Isomorphism.First.Caller.Direct.Forward

/-!
# The active solver realizes a labelled joint dialogue

The attached auxiliary action supplies the second coordinate of
the joint image. All replies are used in the exact order of the
forwarded dialogue. The final joint reply is still unprojected.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Tables.Fixed.Joint

variable {G H P : Type} [Group G] [Group H] [Group P] {d p l : ℕ}
    {R : Faithful.Numbered d p G} {E : Extension d H P}
    {τ : RightAction H (Fin l)} {i : Fin l} (S : Fixed.Scope R H)
    (z : Labelling E τ i) (c : Cells H l)

abbrev liveWord :=
  Active.input (addAuxiliary R z.extra) (z.scope S) (E.restriction z.labels)
    ((z.projection S).cells c)

abbrev liveReply (b : Answer (E.joint z.points)) := Active.answer (z.scope S) b

section

variable {deg k : ℕ} (Y : Active.Solver deg k)
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (T : Fixed.Scope (w.firstBase h hf) H)
    (r : Rates) (hd : 1 ≤ d) (hz : Fixed.Joint.Fits (w.firstBase h hf) z.extra r (w.firstTable h hf))
    (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

include hv in
theorem live_run (s : State) (hs : (localPort deg).prepared d s) :
    let D := z.solve T r (w.firstTable h hf) hd hz c
    ∃ b : Answer (E.joint z.points), Compact (w.p+z.n) b ∧
      (z.projection T).descend b = D.run f ∧
      LocalRun (Resolve.rawPort k w h hf f) Y.code (s.set 0 (liveWord T z c))
        (s.set 0 (liveReply T z b)) (D.requests f)
        (Y.A*((liveWord T z c).length + 2 + d + D.localCost f +
          ((D.requests f).map (Resolve.volume w h hf)).sum)^Y.b) := by
  intro D
  let M := z.inner T r hd c
  let A := addAuxiliary (w.firstBase h hf) z.extra
  let g := localReplies w h hf z.extra z.localInput hz f
  have hg := local_good w h hf z.extra z.localInput hz f hv
  have run := Y.run d hd A A rfl ⟨0,rfl⟩ (z.scope T) (internal r) z.localInput g hg
    (E.restriction z.labels) ((z.projection T).cells c) ((z.projection T).compact c) s hs
  obtain ⟨step,eq⟩ := lift_run w h hf z.extra z.localInput hz f hv M run
  have hc : Compact (w.p+z.n) (M.run g) :=
    Label.Restriction.solve_compact (z.scope T) (internal r) z.localInput hd
      (E.restriction z.labels) ((z.projection T).cells c) g
  refine ⟨M.run g,hc,?_,?_⟩
  · rw [show D = z.solve T r (w.firstTable h hf) hd hz c from rfl,
      Labelling.solve,Query.run,Query.run_bind,Query.run,relay_run]
  · have hm := cost_lift w h hf z.extra z.localInput hz f M
    rw [show D = z.solve T r (w.firstTable h hf) hd hz c from rfl,
      Labelling.solve,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
      Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero]
    exact step.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add (Nat.add_le_add_left (hm.trans (Nat.le_add_left _ _)) _) eq.le) _))

end
end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
