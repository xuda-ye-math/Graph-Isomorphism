import Isomorphism.First.Caller.Direct.Relay
import Isomorphism.First.Caller.Active.Interface

/-!
# Passing a joint label trace through the original raw port

Every Fixed.Joint.internal request of an active solver has an empty local extra
factor. Consequently the same execution realizes the forwarded
dialogue, with exactly the same request volumes.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Faithful (LocalBase)
open GI.Tables.Fixed.Joint

theorem ports_used {Q : Type*} {P : Q → State → State → Prop} {b : Block}
    {s t : State} {l : List Q} {n : ℕ} (h : Block.Eval P b s t n l) :
    ∀ q ∈ l, ∃ u v, P q u v := by
  induction h with
  | basic => simp
  | call h => exact fun q hq => by rw [List.mem_singleton] at hq; subst q; exact ⟨_,_,h⟩
  | seq _ _ ih jh => exact List.forall_mem_append.mpr ⟨ih,jh⟩
  | branch _ ih => exact ih
  | stop => simp
  | step _ _ _ ih jh => exact List.forall_mem_append.mpr ⟨ih,jh⟩

variable {d k : ℕ} {r : Rates} {α : Type}
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (Z : LocalBase d) (u : Tables.Input (w.baseGroup × Z.group))
    (hz : Fixed.Joint.Fits (w.firstBase h hf) Z r (w.firstTable h hf))
    (f : w.FirstReplies h hf r)

abbrev localReplies :=
  Fixed.Joint.induced (w.firstBase h hf) Z r (w.firstTable h hf) u hz f

abbrev lifted (D : Fixed.Cmd (addAuxiliary (w.firstBase h hf) Z) (Fixed.Joint.internal r) u α) :=
  Fixed.Joint.relay (w.firstBase h hf) Z r (w.firstTable h hf) u hz D

abbrev imageRequest :=
  Fixed.Joint.forward (w.firstBase h hf) Z r (w.firstTable h hf) u hz

theorem cost_lift (D : Fixed.Cmd (addAuxiliary (w.firstBase h hf) Z) (Fixed.Joint.internal r) u α) :
    D.localCost (localReplies w h hf Z u hz f) ≤ (lifted w h hf Z u hz D).localCost f := by
  rw [lifted,Fixed.Joint.relay,Query.localCost_substitute]
  exact Nat.le_add_right _ _

variable (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

include hv in
theorem local_good :
    ∀ q : Fixed.Joint.Request (w.firstBase h hf) Z r u,
      q.val.Good (w.p+Z.degree) (localReplies w h hf Z u hz f q) :=
  fun q => Fixed.Joint.restore_good Z q.val (Fixed.Joint.trivial_degree _ _ _ _ q)
    (f (imageRequest w h hf Z u hz q)) (hv _)

include hv in
theorem lift_port (q : Fixed.Joint.Request (w.firstBase h hf) Z r u) (s t : State)
    (hq : Active.port k (addAuxiliary (w.firstBase h hf) Z) (localReplies w h hf Z u hz f)
      q s t) :
    Resolve.rawPort k w h hf f (imageRequest w h hf Z u hz q) s t := by
  refine ⟨hq.2.1,hq.2.2.1.trans (relay_raw _ _ _ hq.1),?_⟩
  exact hq.2.2.2.trans (congrArg (s.set 0)
    (relay_response _ _ _ hq.1 (f (imageRequest w h hf Z u hz q)) (hv _)))

include hv in
theorem lift_run (D : Fixed.Cmd (addAuxiliary (w.firstBase h hf) Z) (Fixed.Joint.internal r) u α)
    {s t : State} {b : Block} {n : ℕ}
    (hr : LocalRun (Active.port k (addAuxiliary (w.firstBase h hf) Z)
      (localReplies w h hf Z u hz f)) b s t (D.requests (localReplies w h hf Z u hz f)) n) :
    LocalRun (Resolve.rawPort k w h hf f) b s t ((lifted w h hf Z u hz D).requests f) n ∧
      ((D.requests (localReplies w h hf Z u hz f)).map
        (Active.volume (addAuxiliary (w.firstBase h hf) Z))).sum =
      (((lifted w h hf Z u hz D).requests f).map (Resolve.volume w h hf)).sum := by
  rw [lifted,Fixed.Joint.relay_requests,List.map_map]
  refine ⟨relabel (imageRequest w h hf Z u hz) (lift_port w h hf Z u hz f hv) hr,?_⟩
  obtain ⟨_,he,_⟩ := hr
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  obtain ⟨_,_,hu⟩ := ports_used he q hq
  exact relay_volume _ _ _ hu.1

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
