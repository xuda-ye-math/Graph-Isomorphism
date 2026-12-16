import Isomorphism.FPT
import Isomorphism.Quartic.Evaluator

/-!
# Keeping the quartic cost of the installed program

The graph construction proves a window estimate for one program. The FPT
interface forgets its rate. Here we keep the estimate at the point where
all ordinary routines have been installed. Classification is still an
explicit premise.
-/

namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation.Affine

/-- Install the ordered fixed-label routine and retain the common witness
for all degrees and all input orders. -/
theorem installed_window (h : GI.CFSG.Factors) : ∃ p : RAM.Program, HasWindow p := by
  let table := installed_matching h
  let render : Terminal.Renders := Terminal.render Terminal.fixed_visible Terminal.labels_visible
  obtain ⟨B, ok⟩ := (implementations_iff h).mpr
    ⟨initializers h table, equations_of_execution h table render,
      auxiliary_of_scripts h (trace_price h) (vector_of_render h
        TableRAM.Lifted.computes (Terminal.Renders.relative render))
        (chart_of_tables h table) (attachment_of_tables h table)⟩
  obtain ⟨R, hr⟩ := remaining_of_live h (rowRoutines h B)
    (fun d hd a N hN y hy => rows_of_starts h B a N hN y hy (ok.starts d hd a N hN y hy))
    ok.active ok.extra
  exact ⟨_, realized_window h (components h R) (ready_of_remaining h R hr)⟩

end GI.Quartic.Model.Reduced.Installed

namespace GI

/-- The full quartic budget follows before passage to an arbitrary
computable degree coefficient. -/
theorem quartic_of_factors (h : CFSG.Factors) : UniformQuarticGI := by
  obtain ⟨_, hw⟩ := Quartic.Model.Reduced.Installed.installed_window h
  exact hw.uniform

/-- The original classification in concrete local models supplies all
the factor estimates used by the algorithm. -/
theorem quartic_of_cfsg (h : CFSG) : UniformQuarticGI :=
  quartic_of_factors h.factors

/-- Absorb the absolute leading constant in the polynomial exponent.
The degree factor is exactly one for degree zero, even on the empty pair. -/
theorem UniformQuarticGI.normalized (h : UniformQuarticGI) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b) := by
  obtain ⟨p, C, a, b, _, run⟩ := h
  refine ⟨p, a, b + Nat.clog 2 C, ?_⟩
  intro n d G H input hG hH enc
  obtain ⟨z, correct, halts⟩ := answers_iff.mp (run n d G H input hG hH enc)
  refine answers_iff.mpr ⟨z, correct, halts.mono ?_⟩
  have hc : C ≤ (n + 2) ^ Nat.clog 2 C :=
    (Nat.le_pow_clog (by decide : 1 < 2) C).trans
      (Nat.pow_le_pow_left (by omega) _)
  rw [QuarticBudget, pow_add, ← Nat.mul_assoc, Nat.mul_comm _ ((n + 2) ^ Nat.clog 2 C),
    ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

/-- The prescribed degree dependence gives a positive primitive recursive
coefficient for every fixed choice of the exponent. -/
theorem quartic_factor (a : ℕ) :
    Primrec (fun d : ℕ => (2 : ℕ) ^ (a * d ^ 4)) ∧
      ∀ d : ℕ, 0 < (2 : ℕ) ^ (a * d ^ 4) := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact ⟨power.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const a)
      (power.comp Primrec.id (Primrec.const 4))), fun _ => Nat.pow_pos (by decide)⟩

/-- All input quantifiers follow the program and the two absolute exponents. -/
theorem quartic_explicit_of_cfsg (h : CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b) :=
  (quartic_of_cfsg h).normalized

open QuarticEvaluator

/-- With the largest row length as the degree, the budget covers the
input, the transition cost and the output in register one. -/
theorem quartic_run_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d ^ 4) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) :=
  evaluator_iff.mp (quartic_explicit_of_cfsg h)

/-- The same program and both exponents work for every common degree
bound and for direct execution on the two ordered adjacency lists. -/
theorem quartic_joint_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d ^ 4) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  (quartic_explicit_of_cfsg h).elim fun p ha =>
    ha.elim fun a hb => hb.elim fun b answers =>
      ⟨p, a, b, answers, (pointwise_iff p a b).mp answers⟩

end GI
