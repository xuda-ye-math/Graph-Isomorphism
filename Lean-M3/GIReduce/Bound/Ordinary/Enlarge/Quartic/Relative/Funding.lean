import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Packet
import GIReduce.Bound.Quartic.Exact.Funding.Budget

/-!
# Short terminal requests with independent work and call budgets

The top, base and bit checks only concern the packet. They do not
use the work monomial or the number of repetitions. The two latter
bounds are substituted at their respective scales.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.RelativeRate

open GI.Bound GI.Height GI.Simple GI.Tables GI.Vector.Homogeneous

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {r : Rates}
    {find a c : Monomial}
    (grant : Reserve.Grants t find (Model.budgetRate t a c r) j)

include grant

theorem budget_work (hd : 5 ≤ d) (hn : 2 ≤ vectorSize t j) :
    a.eval (GI.Quartic.workScale d) (vectorSize t j) + (vectorSize t j)^32768 ≤
      localWork t.other j := by
  apply le_trans _ grant.terminal
  apply le_trans _ (Reserve.substitute hd t j (a.plus ⟨0,32768⟩))
  have h := Monomial.plus_eval a ⟨0,32768⟩ (GI.Quartic.work_pos d) hn
  simpa only [Monomial.eval,pow_zero,one_mul] using h

theorem budget_calls :
    c.eval (Scales.mk d).P (vectorSize t j) ≤ localCalls t.other j := by
  apply le_trans _ grant.permitted.localCalls
  change _ ≤ (c.substitute (Reserve.size t)).eval _ _
  rw [Monomial.substitute_eval,Reserve.size_eval]

variable [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem budget_limits (A : Relative N u w v) (path : Mixed.Reached R e A.profile)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (price : Mixed.Budget t e)
    {G : Type} [Group G] {k s : ℕ} {M : Numbered k s G} {μ : G →* A.G}
    (H : Terminal.Hint d M μ)
    (hi : R.topLog = 0 → H.top.logIndex ≤ (d+2+Nat.clog 2 j.measure)^t.depth) :
    Terminal.Limits R t.rules r H (vectorSize t j) := by
  have U := grant.permitted.toRulesWithin.trans (t.other_within j)
  have hm : vectorSize t j ≤ (Matching.packet (Reserve.size t)).eval (Scales.mk d).P j.measure := by
    rw [Matching.packet_eval,Reserve.size_eval]
    exact Nat.le_self_pow (by decide) _
  refine ⟨?_,(order A path models est price).trans (Nat.mul_le_mul_left _ U.ambient),?_,?_⟩
  · apply le_trans _ U.bits
    change _ ≤ (Matching.bits r (Reserve.size t)).eval _ _
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (r.localPrice.bits.mono_size _ hm) _
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos R.maxLog))
    apply le_trans _ U.base
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (r.auxiliary.mono_size _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet (Reserve.size t)).log_substitute _ hm
  · intro hz
    exact (hi hz).trans (Nat.pow_le_pow_right (by omega) U.index)

end GI.Faithful.Ordinary.Frame.Quartic.RelativeRate
