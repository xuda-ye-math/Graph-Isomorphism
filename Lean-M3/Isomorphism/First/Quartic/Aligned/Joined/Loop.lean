import Isomorphism.First.Quartic.Aligned.Joined.Bus
import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Loop

/-!
# Replacing a fuel argument by a physical continuation bit

A correct restart always has smaller rank. This allows an ordinary
RAM loop to realize the bounded query, preserving the order and
multiplicity of the requests. No unary fuel or rank is retained by
the enclosing loop.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n K : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {u : Perm n}
    {j : Internal d} {R : Frame j} {c : Rules} {E X : Type*}
    (D : Bus K E X (R.Request c)) (W : Wire A B u)
    (step : A.Packet B u → R.ShortProgram c (Sum (Option (A.Ready B u)) (A.Packet B u)))
    (body : Block) (f : R.ShortAnswers c) (good : A.Packet B u → Prop) (cost : ℕ)
    (run : ∀ z, good z → ValidShort f (step z) →
      D.Runs body (true :: W.packet z) (W.tagged ((step z).run f)) ((step z).requests f) cost)
    (drop : ∀ z, good z → ValidShort f (step z) → ∀ v,
      (step z).run f = .inr v → good v ∧ v.height < z.height)

include run drop

theorem loop_run (fuel : ℕ) (z : A.Packet B u) (hg : good z)
    (h : z.height < fuel) (hf : ValidShort f (Iteration.loop step none fuel z)) :
    D.Runs (.loop (.top 0) body) (true :: W.packet z)
      (false :: W.done ((Iteration.loop step none fuel z).run f))
      ((Iteration.loop step none fuel z).requests f) (fuel * (1+cost) + 1) := by
  induction fuel generalizing z with
  | zero => omega
  | succ a ih =>
    unfold ValidShort at hf
    rw [Iteration.loop,Query.requests_bind] at hf
    have hv : ValidShort f (step z) := fun w hw => hf w (List.mem_append_left _ hw)
    have hb := run z hg hv
    rw [Iteration.loop,Query.run_bind,Query.requests_bind,Nat.succ_mul]
    cases ht : (step z).run f with
    | inl v =>
      rw [ht] at hb
      exact (hb.step (D.halt body (W.done v))).le (by omega)
    | inr v =>
      rw [ht] at hb hf
      obtain ⟨hgv,hd⟩ := drop z hg hv v ht
      have hr := ih v hgv (by omega) (fun w hw => hf w (List.mem_append_right _ hw))
      exact (hb.step hr).le (by omega)

end GI.Quartic.Joined
