import GIReduce.Table.SingleExponential.Projected
import GIReduce.Vector.Homogeneous.Enumeration.Lift.Transport

/-!
# Lifting every short question to the enclosing group

The lift pays for the larger generator prefix and the pullback of each
answer. A substitution in the request scale covers arbitrary reply streams.
Passing to the work scale changes only the work exponent.
-/

namespace GI.SingleExponential.Table

open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous
open GI.Vector.Homogeneous.Terminal

def liftedRates (r : Rates) (m : Monomial) : Rates :=
  { r with localPrice :=
    ⟨Lift.uniformWork r m r.localPrice.work r.localPrice.calls,
      Lift.calls r m, Lift.bits r m⟩ }

variable {G H α : Type} [Group G] [Group H] {k s d n n' : ℕ} {r r' : Rates}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)
    (q : Dialogue d r n' G k α)
    (hp : ∀ f, Query.Within (fun w => w.val.measure R) f q (r.limits (Scales.mk d) n'))
    (hn : 2 ≤ n) (ht : T.gens.length ≤ n^12)
    (m : Monomial) (hs : n' ≤ m.eval (requestScale d) n)
    (f : ∀ u : Call d r' n H k, u.val.Reply)

include hp hn ht hs in
theorem transport_priced :
    Query.Within (fun u => u.val.measure T) f (Lift.Enumeration.transport R T i q r' n)
      ((liftedRates r m).limits (Scales.mk d) n) := by
  have h := hp (Query.induced (Lift.Enumeration.resolve R T i r' n) f)
  have ho : Query.Within (fun w => w.val.measure R)
      (Query.induced (Lift.Enumeration.resolve R T i r' n) f) q
      (r.limits (Scales.mk d) (m.eval (requestScale d) n)) :=
    ⟨h.1.trans (r.localPrice.work.mono_size _ hs), h.2.1.trans (r.localPrice.calls.mono_size _ hs),
      fun w hw => (h.2.2 w hw).trans (r.localPrice.bits.mono_size _ hs)⟩
  have hr := Query.Within.substitute ho
    (inner := ⟨(Lift.fee r m).eval (requestScale d) n, 1, (Lift.bits r m).eval (requestScale d) n⟩)
    (fun w hw => Lift.Enumeration.priced R T i w f hn ht
      (by rw [Lift.input, Monomial.substitute_eval]; exact hw))
  refine ⟨hr.1.trans ?_,hr.2.1.trans ?_,hr.2.2⟩
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
    rw [Monomial.product_eval, Monomial.substitute_eval, Monomial.substitute_eval]
    exact le_rfl
  · simp only [Query.Limits.thenRun, Rates.limits, liftedRates, Lift.calls,
      Monomial.substitute_eval, Nat.mul_one, le_refl]

include hp hn ht hs in
theorem transport_metered (hd : 5 ≤ d) :
    Query.Within (fun u => u.val.measure T) f (Lift.Enumeration.transport R T i q r' n)
      (GI.SingleExponential.limits (liftedRates r m).mixed d n) := by
  have h := transport_priced R T i q hp hn ht m hs f
  exact ⟨h.1.trans (as_work _ hd _),h.2⟩

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] (main : GI.CFSG.Factors) (op : ℕ)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (hd : 5 ≤ d) (hg : GammaHat d L) (hN : N.Bounds n)
    (m : Monomial) (hb : (Lift.bits (Row.Enumeration.publicRates op) m).eval (requestScale d) n ≤
      r'.localPrice.bits.eval (requestScale d) n)

noncomputable def tables :
    TablesAt N μ n r' (m.eval (requestScale d) n)
      ((liftedRates (Row.Enumeration.publicRates op) m).mixed.work.eval (workScale d) n)
      ((Lift.calls (Row.Enumeration.publicRates op) m).eval (requestScale d) n) :=
  fun {M} j _ t hv hsize =>
    let q := Row.Enumeration.provider main op hd (Relative.presentation M) (μ.comp j.into)
      t hd (Nat.le_add_right _ _) hg hv hsize
    { body := Lift.Enumeration.transport (Relative.presentation M)
        (Relative.presentation N) j.into q.body r' n
      valid := Lift.Enumeration.correct _ _ _ q.body q.plain μ j.inj j.full q.valid
      priced := fun f => by
        have h := transport_metered (Relative.presentation M) (Relative.presentation N)
          j.into q.body
          (provider_priced main op hd (Relative.presentation M) (μ.comp j.into) t
            (Nat.le_add_right _ _) hg hv hsize)
          ((by decide : 2 ≤ 16).trans hN.large) hN.gens m le_rfl f hd
        exact ⟨h.1,h.2.1,fun w hw => (h.2.2 w hw).trans hb⟩ }

end GI.SingleExponential.Table
