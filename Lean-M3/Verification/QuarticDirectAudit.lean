import GIMachine.Window.Quartic.Price
import Isomorphism.First.Quartic.Direct.Loop

/-!
# Independent checks for the direct Luks RAM routine

These statements expand the observed charge and the guard layout.
An arbitrary suffix, register bank and random-access memory are allowed.
Both outcomes of the recursive candidate test use the same fixed loop.
-/

namespace GI.Verification.QuarticDirectAudit

open GI.RAM GI.Faithful GI.Faithful.Window
open GI.Graph.FirstPlans.Alternative.Direct (registers inner)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer staged pending saved prepared)
open GI.Quartic.Window (algorithm solve)

theorem direct {d : ℕ} (x : Faithful.Input d) (k e : ℕ) (s : State)
    (h : s.reg 0 = x.payload.encode)
    (he : ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+k ≤ i → s.reg i = []) :
    let z := algorithm.run (task x)
    let r := restore x z.1
    let m := z.2 + SmallWork.scan ((16 + x.degree*x.degree)^12) e
    (GeneratorCoset.interpret r).solutions = x.left.solutions ∩ x.right.solutions ∧
    (∀ a, r = some a → a.generators.length ≤ x.degree^2) ∧
    RunsTo (QuarticWindow.directProgram k) s (s.set 0 (x.encodeReply r))
      (QuarticWindow.directFactor k * m^120) :=
  ⟨(Quartic.Window.solve_correct e x).1, (Quartic.Window.solve_correct e x).2,
    QuarticWindow.direct_run k e x s h he⟩

theorem standalone {a d : ℕ} (x : Faithful.Input d) (hd : 5 ≤ d) (hs : x.degree ≤ (2 ^ (d^2)) ^ a) :
    RunsIn QuarticWindow.externalProgram x.payload.encode (x.encodeReply (solve 0 x).1)
      ((QuarticWindow.directFactor 0 + 15) *
        2 ^ (d^4 * (Quartic.luksExponent (a * 2) 0 * 229 * 120))) := by
  rw [pow_mul 2 (d^4)]
  exact QuarticWindow.direct_scaled 0 x hd hs

theorem visible :
    ∃ (p : Program) (C : ℕ), 0 < C ∧ ∀ (a b d N : ℕ) (x : Faithful.Input d),
      5 ≤ d → 16 ≤ N → x.degree ≤ (2 ^ (d^2)) ^ a * (Nat.clog 2 N + 1)^b →
      ∃ r : Option (GeneratorCoset (Equiv.Perm (Fin x.degree))),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn p x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (C * ((2 ^ (d^4)) ^ (Quartic.luksExponent (a * 2) (b * 2) * 229 * 120) *
            N ^ 54960)) :=
  by
    rw [show (229 : ℕ) = Quartic.Window.costPower 0 by decide,
      show (54960 : ℕ) = 2 * Quartic.Window.costPower 0 * 120 by decide]
    exact QuarticWindow.visible

theorem small {d k : ℕ} (x : Faithful.Input d) (e : ℕ) (B : Driver.Code)
    (s : State) (hs : (inner k).prepared d s) (tail : Bits) (h : x.degree+2 ≤ 2 ^ (d^2)) :
    let r := solve e x
    RunsTo (QuarticGuard.select (QuarticDirect.finish k) B.enter)
      ((s.set 0 x.payload.encode).set 28 tail)
      (((s.set 0 (x.encodeReply r.1)).set 28 tail).set 27 [false])
      (200*(x.degree+2+d)^2 + (1 + QuarticWindow.directFactor (3+k) * r.2^120 + 1)) := by
  apply QuarticGuard.enter x s hs tail (QuarticDirect.finish k) B
  rw [ite_eq_left (show x.degree+2 ≤ Quartic.requestScale d from h)]
  exact QuarticDirect.finish_run x s hs tail e

theorem saved_packet (d k n e : ℕ) (x : Faithful.Input d) (tail rest : Bits)
    (words : ℕ → Bits) (mem : Bits → Bool) :
    ∃ s : State, s.reg 0 = x.payload.encode ∧ s.reg 26 = Codec.nat.put d ∧
      s.reg 28 = tail ∧ s.mem = mem ∧
      (∀ i, 29 ≤ i → i < 29+k → s.reg i = words i) ∧
      RunsTo (QuarticWindow.directProgram (5+k))
        (staged k s tail x.payload.encode (Codec.nat.put n ++ rest))
        (staged k s tail (x.encodeReply (solve e x).1) (Codec.nat.put n ++ rest))
        (QuarticWindow.directFactor (5+k) * (solve e x).2^120) := by
  obtain ⟨hs, hw, ht, hm, hp⟩ := prepared k d x.payload.encode tail words mem
  exact ⟨_, hw, hs.2, ht, hm, hp, QuarticDirect.direct e x _ hs tail n rest⟩

theorem accepted {d k n N : ℕ} (x : Faithful.Input d) (B : Driver.Code)
    (s : State) (hs : (inner k).prepared d s) (tail rest : Bits) (hn : n+1 ≤ N)
    (ht : route (2 ^ (d^2)) n x.degree = .recurse) :
    RunsTo (QuarticDirect.loop k B) (pending k s tail x.payload.encode (saved n rest))
      ((buffer k).child s tail x.payload.encode (saved n rest))
      ((244 + QuarticWindow.directFactor (5+k)) * N^120) := by
  have hx := recursive_lt ht
  exact QuarticDirect.admitted B x s hs tail n rest hn (by omega) (recurse_iff.mp ht).2.2

theorem rejected {d k n N i j : ℕ} (x : Faithful.Input d) (e : ℕ) (B : Driver.Code)
    (s : State) (hs : (inner k).prepared d s) (tail rest : Bits) (hn : n+1 ≤ N)
    (ht : route (2 ^ (d^2)) n x.degree = .direct) (hv : (solve e x).2 ≤ N)
    {u t : State}
    (cont : RunsTo B.resume (staged k s tail (x.encodeReply (solve e x).1) (saved n rest)) u i)
    (next : RunsTo (QuarticDirect.loop k B) u t j) :
    RunsTo (QuarticDirect.loop k B) (pending k s tail x.payload.encode (saved n rest)) t
      ((244 + QuarticWindow.directFactor (5+k)) * N^120 + i + j) := by
  have hx : x.degree+1 ≤ N := (Nat.le_succ _).trans
    ((Actual.degree_add_two x).trans ((Actual.size_le algorithm e x).trans hv))
  exact QuarticDirect.rejected B e x s hs tail n rest hn hx
    (direct_iff.mp ht).2.2.not_ge hv cont next

#print axioms QuarticWindow.invoke
#print axioms QuarticWindow.service_run
#print axioms QuarticWindow.recover_run
#print axioms QuarticWindow.resolve_run
#print axioms QuarticWindow.direct_run
#print axioms QuarticWindow.direct_external
#print axioms QuarticWindow.direct_exact
#print axioms QuarticWindow.direct_scaled
#print axioms QuarticWindow.small_scaled
#print axioms QuarticWindow.visible
#print axioms QuarticDirect.finish_run
#print axioms QuarticDirect.small_intervals
#print axioms QuarticDirect.fee_bound
#print axioms QuarticDirect.direct
#print axioms QuarticDirect.admitted
#print axioms QuarticDirect.rejected
#print axioms direct
#print axioms standalone
#print axioms visible
#print axioms small
#print axioms saved_packet
#print axioms accepted
#print axioms rejected

end GI.Verification.QuarticDirectAudit
