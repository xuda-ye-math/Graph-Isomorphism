import GIReduce.Bound.Quartic.Window.Closed
import GIReduce.Bound.Quartic.Window.Price

/-!
# Independent statements for the localized Luks procedure

The tests use the upstream entry point and its concrete closed backend.
They also check composition order on the window, the serialized input,
and the full coset returned on the original domain.
-/

open GI GI.Faithful GI.Faithful.Window
open GraphIso GraphIso.Cost GraphIso.Sims GraphIso.Solver GraphIso.TM

section Entry

variable {n c d : ℕ} (xy : StrData × StrData) (w : WinData) (σd : PermData) (gs : GensData)
    (hw : w.Valid n) (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n))
include hw hσ hgs hinv

example (h : ∀ H : Subgroup (Equiv.Perm (Fin n)), H ≤ GensData.denote n gs →
      ∀ (k : ℕ) (φ : H →* Equiv.Perm (Fin k)), 2 ≤ k → k ≤ n →
        MulAction.IsPreprimitive φ.range (Fin k) → Nat.card φ.range ≤ k ^ c) :
    ∃ (z : AnswerData Ty.unit) (tr : Trace Signature.empty),
      Runs Ctx.empty.O (luksSolver.proc Ty.denote)
        ((solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)).subst ssImpl) z tr ∧
      tr.localCost ≤ luksSimsCost n gs.length w.1.length c ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) z ∧
      ∀ a : CosetData Ty.unit, z = some a → a.2.gens.length ≤ n^2 :=
  Quartic.Luks.solve_luks (xy := xy) h hw hσ hgs hinv

example (h : GammaHat d (GensData.denote n gs)) :
    ∃ (z : AnswerData Ty.unit) (tr : Trace Signature.empty),
      Runs Ctx.empty.O (luksSolver.proc Ty.denote)
        ((solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)).subst ssImpl) z tr ∧
      tr.localCost ≤ 6640 * (n + 1) ^ (3 * (9409 * d^2 + Nat.log 2 n + 1) + 5) +
        60 * gs.length * (n + 1) ^ 2 ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) z ∧
      ∀ a : CosetData Ty.unit, z = some a → a.2.gens.length ≤ n^2 :=
  Quartic.Luks.solve_of_gammaHat (xy := xy) h hw hσ hgs hinv

end Entry

example (q : Task) :
    let r := Quartic.Window.algorithm.run q
    (∀ g : Equiv.Perm (Fin q.n),
      g⁻¹ ∈ (GeneratorCoset.interpret r.1).solutions ↔
        q.shift⁻¹ * g ∈ Subgroup.closure {h | h ∈ q.gens} ∧
          ∀ i : Fin q.n, q.mark i = q.mark (g i)) ∧
    (∀ a : CosetData Ty.unit, Quartic.Window.output q = some a → a.2.gens.length ≤ q.n^2) ∧
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (luksSolver.proc Ty.denote)
        ((solveEntry Ty.unit Ty.denote (Closed.input q)).subst ssImpl)
        (Quartic.Window.output q) tr ∧
      tr.localCost ≤ r.2 ∧
      Bridge.decode q (Quartic.Window.output q) = r.1 ∧
      (Closed.encode q).length + (ser Closed.outputType (Quartic.Window.output q)).length + 1 ≤
        100 * (q.n + 1)^6 + 60 * q.gens.length * (q.n + 1)^2 := by
  obtain ⟨tr, hr, hc⟩ := Quartic.Window.Closed.execution q
  exact ⟨(Quartic.Window.correct q).1,
    (Quartic.Window.observed q (Quartic.Window.universal q)).2.2.2,
    tr, hr, hc, rfl, Quartic.Window.Closed.data_bound q⟩

example (q : Task) (h : q.n ≤ 1) : (Quartic.Window.algorithm.run q).1 ≠ none := by
  have : Subsingleton (Fin q.n) := ⟨fun i j => Fin.ext (by omega)⟩
  have hs : q.shift = 1 := Subsingleton.elim _ _
  have hm := ((Quartic.Window.correct q).1 1).mpr
    ⟨by rw [hs, inv_one, mul_one]; exact Subgroup.one_mem _, fun _ => rfl⟩
  intro hn
  rw [hn] at hm
  exact hm

example {d a : ℕ} (x : Input d) (e : ℕ) (hd : 5 ≤ d) (hn : x.degree ≤ (2 ^ (d^2)) ^ a) :
    let r := Quartic.Window.solve e x
    (GeneratorCoset.interpret r.1).solutions = x.left.solutions ∩ x.right.solutions ∧
    (∀ z, r.1 = some z → z.generators.length ≤ x.degree^2) ∧
    x.payload.encode.length + (x.encodeReply r.1).length ≤ r.2 ∧
    (task x).setup + (Quartic.Window.algorithm.run (task x)).2 ≤ r.2 ∧
    r.2 ≤ (2 ^ (d^4)) ^ (Quartic.luksExponent (a * 2) 0 * (12 * (19 + e) + 1)) :=
  ⟨(Quartic.Window.solve_correct e x).1, (Quartic.Window.solve_correct e x).2,
    (Quartic.Window.paid e x).1, (Quartic.Window.paid e x).2,
    Quartic.Window.direct_priced e x hd hn⟩

example {d a b N : ℕ} (x : Input d) (e : ℕ) (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ (2 ^ (d^2)) ^ a * (Nat.clog 2 N + 1)^b) :
    (Quartic.Window.solve e x).2 ≤
      (2 ^ (d^4)) ^ (Quartic.luksExponent (a * 2) (b * 2) * (12 * (19 + e) + 1)) *
        N ^ (2 * (12 * (19 + e) + 1)) :=
  Quartic.Window.small_priced e x hd hN hn

#print axioms GI.Quartic.Luks.luks_transitive_case
#print axioms GI.Quartic.Luks.luks_spec
#print axioms GI.Quartic.Luks.luksEntry_spec
#print axioms GI.Quartic.Luks.sims_entry
#print axioms GI.Quartic.Luks.sims_entry_price
#print axioms GI.Quartic.Luks.solve_luks
#print axioms GI.Quartic.Luks.primBounded_of_gammaHat
#print axioms GI.Quartic.Luks.solve_of_gammaHat
#print axioms GI.Quartic.Window.entry_spec
#print axioms GI.Quartic.Window.universal
#print axioms GI.Quartic.Window.terminates
#print axioms GI.Quartic.Window.observed
#print axioms GI.Quartic.Window.proper
#print axioms GI.Quartic.Window.correct
#print axioms GI.Quartic.Window.price
#print axioms GI.Quartic.Window.Closed.entry_wf
#print axioms GI.Quartic.Window.Closed.execution
#print axioms GI.Quartic.Window.Closed.answer_length
#print axioms GI.Quartic.Window.Closed.data_bound
#print axioms GI.Quartic.Window.Closed.machine
#print axioms GI.Quartic.Window.task_class
#print axioms GI.Quartic.Window.solve_correct
#print axioms GI.Quartic.Window.paid
#print axioms GI.Quartic.Window.charge
#print axioms GI.Quartic.Window.direct_priced
#print axioms GI.Quartic.Window.small_priced
