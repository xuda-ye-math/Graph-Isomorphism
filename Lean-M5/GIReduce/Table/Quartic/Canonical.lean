import GIReduce.Table.Quartic.Prepare
import GIReduce.Table.Quartic.Labels

/-!
# Recovering the numbered columns of a prepared radical

The radical profile records a base and a list of upper endpoints.
Each surviving chart is exactly the ordinary seed numbering computed
from its two endpoints. Thus recomputing the charts from the profile
preserves even the order of the points and clusters.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Quartic GI.Simple GI.Tables.Fixed.Radical GI.Tables.Label

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x}

theorem width_eq (d : ℕ) : width d = (Scales.mk d).r ^ 2 * (34 + exponent d) := by
  rw [width,narrow,Scales.P,← Nat.pow_mul,Nat.clog_pow _ _ (by decide)]
  congr 1
  unfold sparseExponent
  omega

theorem width_le (hd : 5 ≤ d) : width d ≤ 9444 * d ^ 2 := by
  have hr : (Scales.mk d).r ^ 2 ≤ d ^ 2 :=
    Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (degree_pow hd)) _
  have h := Nat.mul_div_le (9409 * d ^ 2) ((Scales.mk d).r ^ 2)
  rw [width_eq,exponent,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

def Canonical (z : State x (exponent d)) : Prop :=
  ∀ c ∈ z.columns, c.chart = .numbered c.step.context.seed.numbered (numbered c.step.context.seed)

namespace Canonical

variable {z : State x (exponent d)} (r : Rates)

theorem advance (hz : Canonical z) (h : z.base.group < z.current.group) :
    Canonical (z.advance (locator r d) h).1.val := by
  dsimp only [State.advance]
  split
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | he
    · rfl
    exact hz c he
  exact fun _ hc => False.elim (List.not_mem_nil hc)

theorem finish (n : ℕ) (h : z.weight < n) (hz : Canonical z) :
    Canonical (State.finish (locator r d) n z h).1.toState := by
  induction n generalizing z with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [State.finish]
    split
    · exact hz
    exact ih _ (advance r hz _)

theorem computed (x : ImageTask d k) : Canonical (decompose r x).1.toState :=
  finish r _ _ (fun _ hc => False.elim (List.not_mem_nil hc))

theorem prepared (x : ImageTask d 10) : Canonical (prepare r x).z.toState := by
  rw [prepare_result]
  exact computed _ _

def marking (step : Step B U) : Marking x.P :=
  let w := step.context.seed.numbered
  (Correcting.numbered (B := B) (U := U) (Labels.trivial x) 0 w.coordinates w.number
    (step.context.embeds w.coordinates w.positive) (numbered step.context.seed)).toMarking

def marks (l : List (Column B (exponent d))) : Marking x.P :=
  l.foldr (fun c m => (marking c.step).join m) (Marking.singleton x.P)

theorem marks_eq (hd : 5 ≤ d) (z : Done x (exponent d)) (hz : Canonical z.toState) :
    Labels.marks hd z = marks z.columns := by
  unfold Canonical at hz
  unfold Labels.marks Done.marking Combine.marks marks
  revert hz
  induction z.columns with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro hz
    rw [List.forall_mem_cons] at hz
    obtain ⟨U,step,chart⟩ := c
    obtain ⟨he,hcs⟩ := hz
    dsimp only at he
    rw [he]
    rw [List.foldr_cons,List.foldr_cons,ih hcs]
    rfl

end Canonical

end GI.Tables.Fixed.Quartic
