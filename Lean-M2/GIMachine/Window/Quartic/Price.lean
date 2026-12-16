import GIMachine.Window.Quartic.Direct
import GIReduce.Bound.Quartic.Window.Price

/-!
# Quartic bit cost of a standalone faithful intersection

The bit machine receives only the serialized payload. The parameter,
the reserve exponent and the limit on the degree enter only the estimate.
-/

namespace GI.RAM.QuarticWindow

open GI.Faithful GI.Quartic
open GI.Quartic.Window (costPower solve)

variable {d a b N : ℕ} (e : ℕ) (x : Input d)

theorem direct_scaled (hd : 5 ≤ d) (hn : x.degree ≤ requestScale d ^ a) :
    RunsIn externalProgram x.payload.encode (x.encodeReply (solve e x).1)
      ((directFactor 0 + 15) * workScale d ^ (luksExponent (a * 2) 0 * costPower e * 120)) := by
  rw [pow_mul]
  exact (direct_external e x).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (GI.Quartic.Window.direct_priced e x hd hn) _))

theorem small_scaled (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ requestScale d ^ a * (Nat.clog 2 N + 1)^b) :
    RunsIn externalProgram x.payload.encode (x.encodeReply (solve e x).1)
      ((directFactor 0 + 15) * (workScale d ^ (luksExponent (a * 2) (b * 2) * costPower e * 120) *
        N ^ (2 * costPower e * 120))) := by
  rw [pow_mul, pow_mul N, ← mul_pow]
  exact (direct_external e x).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (GI.Quartic.Window.small_priced e x hd hN hn) _))

/-- The visible permutations alone describe the entire intersection. -/
theorem visible :
    ∃ (p : Program) (C : ℕ), 0 < C ∧ ∀ (a b d N : ℕ) (x : Input d),
      5 ≤ d → 16 ≤ N → x.degree ≤ requestScale d ^ a * (Nat.clog 2 N + 1)^b →
      ∃ r : Option (GeneratorCoset (Window.Table x.degree)),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn p x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (C * (workScale d ^ (luksExponent (a * 2) (b * 2) * costPower 0 * 120) *
            N ^ (2 * costPower 0 * 120))) := by
  refine ⟨externalProgram, directFactor 0 + 15,
    (by decide : 0 < 15).trans_le (Nat.le_add_left _ _), ?_⟩
  intro a b d N y hd hN hn
  have hg := GI.Quartic.Window.solve_correct 0 y
  refine ⟨y.numberedReply (solve 0 y).1, y.visible_reply _ hg, ?_, small_scaled 0 y hd hN hn⟩
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project, List.length_map]
  exact hg.2 r hr

end GI.RAM.QuarticWindow
