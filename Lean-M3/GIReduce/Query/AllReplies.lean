import GIReduce.Query.Bounds

/-!
# Cost substitution for all legal representatives

A deterministic service sees the same request as the same input, but in
a reduction proof it can be useful to allow a fresh compressed witness at
every occurrence. The universal trace rules here cover that stronger case.
-/

namespace GI.Query

universe u v w u' v' z

variable {Q : Type u} {Reply : Q → Type v} {α : Type w} {β : Type z}
    {R : Type u'} {Response : R → Type v'}

def Safe (c : Contract Reply) : Query Reply α → Prop
  | .done _ => True
  | .charge _ p => Safe c p
  | .ask q k => c.legal q ∧ ∀ a, c.accepts q a → Safe c (k a)

variable {c : Contract Reply} {p : Query Reply α}

theorem Safe.hasTrace (h : Safe c p)
    (exists_reply : ∀ q, c.legal q → ∃ a, c.accepts q a) :
    ∃ x log t, ValidTrace c p x log t := by
  induction p with
  | done x => exact ⟨_, _, _, .done x⟩
  | charge fee _ ih =>
    obtain ⟨x, l, t, ht⟩ := ih h
    exact ⟨_, _, _, .charge fee ht⟩
  | ask q k ih =>
    obtain ⟨a, ha⟩ := exists_reply q h.1
    obtain ⟨x, l, t, ht⟩ := ih a (h.2 a ha)
    exact ⟨_, _, _, .ask ha ht⟩

theorem Safe.bind {f : α → Query Reply β} (hp : Safe c p)
    (hf : ∀ x log t, ValidTrace c p x log t → Safe c (f x)) :
    Safe c (p.bind f) := by
  induction p with
  | done x => exact hf _ _ _ (.done x)
  | charge n _ ih =>
    rw [Query.bind, Safe]
    exact ih hp (fun _ _ _ hx => hf _ _ _ (.charge n hx))
  | ask q k ih =>
    rw [Query.bind, Safe]
    exact ⟨hp.1, fun a ha => ih a (hp.2 a ha) (fun _ _ _ hx => hf _ _ _ (.ask ha hx))⟩

/-- Bounds on every occurrence, including input and response sizes. -/
def TraceWithin (spec : Contract Reply) (p : Query Reply α) (b : Limits) : Prop :=
  Safe spec p ∧ ∀ x l t, ValidTrace spec p x l t →
    t ≤ b.work ∧ l.length ≤ b.calls ∧ ∀ e ∈ l, spec.inputBits e.1 ≤ b.bits

variable {d : Contract Response} {resolve : ∀ q, Query Response (Reply q)} {inner outer : Limits}

structure Implements (c : Contract Reply) (d : Contract Response)
    (resolve : ∀ q, Query Response (Reply q)) (b : Limits) : Prop where
  safe : ∀ q, c.legal q → TraceWithin d (resolve q) b
  correct : ∀ q, c.legal q → ∀ a log t, ValidTrace d (resolve q) a log t → c.accepts q a

theorem Safe.substitute (hp : Safe c p) (imp : Implements c d resolve inner) :
    Safe d (p.substitute resolve) := by
  induction p with
  | done _ => trivial
  | charge _ _ ih => exact ih hp
  | ask q k ih =>
    rw [Query.substitute]
    exact (imp.safe q hp.1).1.bind fun a l t ha =>
      ih a (hp.2 a (imp.correct q hp.1 a l t ha))

theorem trace_substitute {x : α} {log : Log Response} {fee : Nat}
    (hp : Safe c p) (imp : Implements c d resolve inner)
    (tr : ValidTrace d (p.substitute resolve) x log fee) :
    ∃ l t, ValidTrace c p x l t ∧ fee ≤ t + l.length * inner.work ∧
      log.length ≤ l.length * inner.calls ∧ ∀ e ∈ log, d.inputBits e.1 ≤ inner.bits := by
  induction p generalizing log fee with
  | done a =>
    rw [Query.substitute] at tr
    cases tr
    exact ⟨_, _, .done _, by simp⟩
  | charge n p ih =>
    rw [Query.substitute] at tr
    cases tr with
    | charge _ tr =>
      obtain ⟨l, t, h, hfee, hrest⟩ := ih hp tr
      exact ⟨_, _, .charge n h, by omega, hrest⟩
  | ask q k ih =>
    rw [Query.substitute, validTrace_bind_iff] at tr
    obtain ⟨a, l, r, u, v, ha, ht, rfl, rfl⟩ := tr
    have ok := imp.correct q hp.1 _ _ _ ha
    obtain ⟨hu, hl, he⟩ := (imp.safe q hp.1).2 _ _ _ ha
    obtain ⟨ls, t, h, hv, hr, hf⟩ := ih a (hp.2 a ok) ht
    refine ⟨_, _, .ask ok h, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro e hh
      exact (List.mem_append.mp hh).elim (he e) (hf e)

theorem TraceWithin.substitute (hp : TraceWithin c p outer) (imp : Implements c d resolve inner) :
    TraceWithin d (p.substitute resolve) (outer.thenRun inner) := by
  refine ⟨hp.1.substitute imp, ?_⟩
  intro x l t ht
  obtain ⟨ls, u, h, hfee, hcalls, hbits⟩ := trace_substitute hp.1 imp ht
  obtain ⟨hu, hl, _⟩ := hp.2 _ _ _ h
  exact ⟨Nat.le_trans hfee (Nat.add_le_add hu (Nat.mul_le_mul_right _ hl)),
    Nat.le_trans hcalls (Nat.mul_le_mul_right _ hl), hbits⟩

end GI.Query
