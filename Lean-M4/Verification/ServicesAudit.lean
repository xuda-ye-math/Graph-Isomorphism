import Isomorphism.Services

/-!
# Independent audit of the conditional program composition

Three inputs remain to be constructed. The controller supplies finite call
code with a trace bound. The strategy supplies the two structural passes,
the direct and projection algorithms, and a reduction of explicit tables.
The simulation supplies one program for the exact paired generator lists,
with a polynomial overhead and restoration of the calling frame.

The proof below links the simulation directly using the exact list of the
strategy. It does not use the choice of abstract solver made by the payload
adapter. The public cost is checked on one fixed halting run for *all*
legal external degree bounds at once.
-/

namespace GI.Verification.ServicesAudit

open GI.Graph GI.RAM

variable {n d : ℕ} {ctx : Interface}

/-- No register initially holds a separate degree word, even when it is
the input register. The initial memory is empty. -/
theorem no_degree_word (r s : Rows n) (i d : ℕ) :
    (State.initial (encodeInput r s)).reg i ≠ Codec.nat.put d ∧
      ∀ a, (State.initial (encodeInput r s)).mem a = false := by
  refine ⟨?_, fun _ => rfl⟩
  by_cases hi : i = 0
  · subst i
    change encodeInput r s ≠ Codec.nat.put d
    intro h
    have he := Codec.nat.read_put n ((Codec.rowPair n).put (r, s))
    change Codec.nat.read (encodeInput r s) = _ at he
    have ht := Codec.nat.read_put d []
    rw [List.append_nil] at ht
    rw [h, ht, Option.some.injEq, Prod.mk.injEq] at he
    have hlen := congrArg List.length he.2
    simp only [Codec.rowPair, Codec.pair, Codec.rows, Codec.vector, Codec.via, Codec.list,
      List.length_append, Codec.nat_length, List.length_nil] at hlen
    omega
  · intro h
    have he := congrArg List.length h
    simp [State.initial, hi] at he

theorem must_prepare (r s : Rows n) (D : ℕ) :
    ¬ ctx.prepared D (State.initial (encodeInput r s)) :=
  fun h => (no_degree_word r s ctx.degree D).1 h.2

theorem degree_unique {s : State} {e : ℕ} (h : ctx.prepared d s) (h' : ctx.prepared e s) :
    d = e := Codec.nat.injective (h.2.symm.trans h'.2)

theorem port_frame {f : StringSolver d} {q : Request d} {s t : State}
    (h : ctx.port f q s t) :
    s.reg ctx.degree = Codec.nat.put d ∧ t.reg ctx.degree = Codec.nat.put d ∧
      t.mem = s.mem ∧ (∀ i, i ≠ ctx.slot → t.reg i = s.reg i) := by
  obtain ⟨hp, _, rfl⟩ := h
  exact ⟨hp.2, (State.set_other _ ctx.different _).trans hp.2, rfl,
    fun _ hi => State.set_other _ hi _⟩

/-- Unconditional inhabitation of the controller's abstract solver premise. -/
example : ∃ f : StringSolver d, Compressed f :=
  ⟨compressSolver (enumerateSolver d), compressed _⟩

variable (M : Strategy)

theorem paired_answer (hd : 5 ≤ d) (w : Payload) (h : GammaHat d (listGroup w.body.1))
    (hf : w.FaithfulFirst) :
    (M.reply w hd h).length ≤ w.p * w.p ∧
    (∀ g : PermPair w.p w.x, g ∈ Subgroup.closure {a | a ∈ M.reply w hd h} ↔
        g ∈ Subgroup.closure {a | a ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
    (M.raw w hd h).2 ≤
      2 ^ (M.work.param * d * loglogUp d) * (w.encode.length + 2) ^ (4 * M.work.size) := by
  obtain ⟨he, hl⟩ := M.correct hd w h hf
  refine ⟨hl, ?_, by simpa only [Budget, Nat.one_mul] using M.price hd w h⟩
  intro g
  change g ∈ listGroup (M.reply w hd h) ↔ _
  rw [he, Payload.answer, Subgroup.mem_inf, Payload.acting, mem_point_string]
  rfl

/-- An independent list lift. Every generator and repetition is retained. -/
noncomputable def literal (hd : 5 ≤ d) : StringSolver d := fun q =>
  Classical.choose (q.reply_exists _ (M.correct hd _ q.payload_class q.first_injective).1)

theorem literal_list (hd : 5 ≤ d) (q : Request d) :
    q.numberedReply (literal M hd q) = M.reply q.payload hd q.payload_class :=
  Classical.choose_spec (q.reply_exists _ (M.correct hd _ q.payload_class q.first_injective).1)

theorem literal_short (hd : 5 ≤ d) : Compressed (literal M hd) := by
  intro q
  have hl := (M.correct hd _ q.payload_class q.first_injective).2
  rw [← literal_list, Request.numberedReply, List.length_map] at hl
  exact hl

variable (I : Simulation ctx M)

def serviceC := I.A * 3 ^ I.k

def serviceA := (M.work.param + 1) * I.k

def serviceB := (4 * M.work.size + 1) * I.k

theorem literal_implementation (hd : 5 ≤ d) :
    Block.Implements I.program (ctx.port (literal M hd))
      (fun q => Budget (serviceC M I) (serviceA M I) (serviceB M I) q.payload.encode.length d) := by
  rintro q s _ ⟨hs, hw, rfl⟩
  have he : replyBits q (literal M hd q) =
      q.payload.output (M.reply q.payload hd q.payload_class) :=
    congrArg q.payload.output (literal_list M hd q)
  rw [he]
  exact (I.run d hd _ q.payload_class q.first_injective s hs hw).mono
    (Budget.overhead _ _ (M.price hd _ q.payload_class))

/-- The adapter must agree on every reachable prepared state. No global
inhabitation requirement on the caller's ready-frame predicate is used. -/
theorem adapter_agrees (hd : 5 ≤ d) (q : Request d) (s : State)
    (hs : ctx.prepared d s) (hw : s.reg ctx.slot = q.payload.encode) :
    I.payload.toString.solve d q = literal M hd q := by
  obtain ⟨_, h₁, _⟩ := I.payload.toString.execute d hd q s _ ⟨hs, hw, rfl⟩
  obtain ⟨_, h₂, _⟩ := literal_implementation M I hd q s _ ⟨hs, hw, rfl⟩
  have h := (h₁.halts.unique h₂.halts).2
  apply q.replyBits_injective
  simpa only [State.set_here] using congrArg (fun t => t.reg ctx.slot) h

variable (caller : Controller ctx)

def positiveC := caller.A + 12 * serviceC M I * 409602 ^ serviceB M I

def outputB := max caller.k (2 + 12 * serviceB M I)

def publicC := positiveC M I caller * 2 ^ (serviceA M I * 5 * loglogUp 5) + 9

/-- Reconstruct the call trace with the independently lifted solver. -/
theorem linked (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (hn : 0 < n) (hr : Presents r G) (hs : Presents s H) :
    ∃ ans, Correct G H ans ∧
      RunsIn (Block.link I.program caller.code) (encodeInput r s) ((Codec.answer n).put ans)
        (Budget (positiveC M I caller) (serviceA M I) (outputB M I caller)
          n (max 5 (max r.degree s.degree))) := by
  obtain ⟨hg, hh⟩ := (actualDegree_le_iff hr hs _).mp le_rfl
  have hd : 5 ≤ internalDegree r s := le_max_left _ _
  have short := literal_short M hd
  obtain ⟨final, work, qs, eval, code, visits, outside⟩ :=
    caller.simulate G H r s hn hr hs hg hh (literal M hd) short
  obtain ⟨ans, ok, out⟩ := code.exact (GI.flags_of_string _ G H hg hh)
  obtain ⟨count, width⟩ := visits.bounds short
  refine ⟨ans, ok, eval.runsIn out (literal_implementation M I hd) ?_⟩
  rw [← out]
  exact GraphCost.combined qs (fun q => q.payload.encode.length) _ _ _ _ _ _ _ _ outside count width

/-- The program is the empty-input wrapper of the literal linked code.
The output, exact cost and final state are all fixed before d appears. -/
theorem public_run (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (hr : Presents r G) (hs : Presents s H) :
    0 < publicC M I caller ∧
    ∃ (cost : ℕ) (t : State) (ans : Option (Equiv.Perm (Fin n))),
      Halts ⟨[withEmpty (Block.link I.program caller.code)], State.initial (encodeInput r s)⟩ cost t ∧
      (Codec.answer n).decode (t.reg 1) = some ans ∧ Correct G H ans ∧
      ∀ D : ℕ, DegreeBound G D → DegreeBound H D →
        (encodeInput r s).length + cost + (t.reg 1).length ≤
          publicC M I caller * 2 ^ (serviceA M I * D * loglogUp D) *
            (n + 2) ^ outputB M I caller := by
  refine ⟨Nat.succ_pos _, ?_⟩
  let C := positiveC M I caller * 2 ^ (serviceA M I * 5 * loglogUp 5)
  let p := Block.link I.program caller.code
  cases n with
  | zero =>
    obtain ⟨cost, t, halt, out, bound⟩ := empty_run p r s
    refine ⟨cost, t, _, halt, ?_, correct_empty G H, ?_⟩
    · rw [out, Codec.decode_put]
    intro D _ _
    rw [out]
    exact le_trans bound (le_trans (Nat.le_add_left _ _)
      (budget_add_constant C 9 (serviceA M I) (outputB M I caller) 0 D))
  | succ n =>
    have hn := Nat.succ_pos n
    obtain ⟨ans, ok, run⟩ := linked M I caller G H r s hn hr hs
    obtain ⟨cost, t, halt, out, bound⟩ := positive_run p r s hn run
    refine ⟨cost, t, ans, halt, ?_, ok, ?_⟩
    · rw [out, Codec.decode_put]
    intro D hg hh
    have hd := (actualDegree_le_iff hr hs D).mpr ⟨hg, hh⟩
    rw [out]
    exact le_trans bound (le_trans
      (Nat.add_le_add (budget_internal hd) (by decide : 1 ≤ 9))
      (budget_add_constant C 9 (serviceA M I) (outputB M I caller) (n+1) D))

include M I caller in
/-- Reassemble the public proposition from the displayed constants. -/
theorem reassembled : UniformGI := by
  refine ⟨withEmpty (Block.link I.program caller.code), publicC M I caller,
    serviceA M I, outputB M I caller, Nat.succ_pos _, ?_⟩
  rintro n d G H _ hg hh ⟨r, s, hr, hs, rfl⟩
  obtain ⟨_, cost, t, ans, halt, out, ok, work⟩ := public_run M I caller G H r s hr hs
  exact ⟨t.reg 1, ans, ⟨cost, t, halt, rfl, work d hg hh⟩, out, ok⟩

end GI.Verification.ServicesAudit

#check GI.main_of_services
#check GI.Verification.ServicesAudit.public_run
#print axioms GI.main_of_services
#print axioms GI.positive_of_services
#print axioms GI.Verification.ServicesAudit.reassembled
#print axioms GI.Verification.ServicesAudit.adapter_agrees
#print axioms GI.Verification.ServicesAudit.no_degree_word
#print axioms GI.Graph.Strategy.correct
#print axioms GI.Graph.Strategy.price
