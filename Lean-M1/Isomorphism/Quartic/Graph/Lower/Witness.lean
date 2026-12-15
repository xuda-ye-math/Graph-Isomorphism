import Isomorphism.Quartic.Graph.Lower.Complete
import Isomorphism.Quartic.Graph.Witness

/-!
# The public graph witness from a large faithful expansion

The entire prepared-table calculation is installed before the large
block is supplied. Its register reserve is fixed once for all inputs.
Correctness of the expansion on the visited requests and the three
size estimates on every transcript are separate hypotheses.
-/

noncomputable section

namespace GI.Quartic.Table

open GI.Tables

def largeProgram (r : Rates) (k : ℕ) (hk : 40 + max 25 (Transitive.width r) ≤ k)
    (body : RAM.Block) : RAM.Program :=
  preparedProgram k r (prepared 40 k r hk).code body

variable {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}

section

variable (r : Rates) {k : ℕ} (hk : 40 + max 25 (Transitive.width r) ≤ k)
    (E : Large.Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

include e correct priced

theorem large_bound :
    let code := largeProgram r k hk E.code
    ∃ C a b : ℕ, 0 < C ∧
      (∀ n d, OnOrder code n d (QuarticBudget C a b n d)) ∧
      ∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
        OnOrder code n d (C * (n + 2) ^ (2 * (a * K) + b)) := by
  obtain ⟨pos, run, window⟩ := prepared_bound r (k := k) (by omega)
    (prepared 40 k r hk) E e correct priced
  exact ⟨_, _, _, pos, run, window⟩

theorem large_witness :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers (largeProgram r k hk E.code) G H input (C * 2 ^ (a * d ^ 4) * (n + 2) ^ b) := by
  obtain ⟨C,a,b,pos,run,_⟩ := large_bound r hk E e correct priced
  exact ⟨C,a,b,pos,run⟩

include hk E in
theorem uniform_of_large : UniformQuarticGI := by
  obtain ⟨C,a,b,pos,run⟩ := large_witness r hk E e correct priced
  exact ⟨largeProgram r k hk E.code,C,a,b,pos,run⟩

end

/-- Unit monomials suffice as the initial annotations. The table
construction supplies its own estimates for all resulting programs. -/
def unitRates : Rates :=
  ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩,0⟩

def reserve := 40 + max 25 (Transitive.width unitRates)

def fixedProgram := largeProgram unitRates reserve le_rfl

theorem fixed_witness (E : Large.Algorithm reserve S)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced) :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers (fixedProgram E.code) G H input (C * 2 ^ (a * d ^ 4) * (n + 2) ^ b) :=
  large_witness unitRates le_rfl E 0 correct priced

theorem uniform_of_fixed (E : Large.Algorithm reserve S)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced) :
    UniformQuarticGI :=
  uniform_of_large unitRates le_rfl E 0 correct priced

end GI.Quartic.Table
