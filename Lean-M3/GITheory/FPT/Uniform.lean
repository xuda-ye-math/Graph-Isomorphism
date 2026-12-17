import GITheory.FPT.Scale
import GIModel.FPT

/-!
# Fixed catalog padding preserves uniform fixed-parameter tractability

The internal degree can be raised to the maximum sporadic order. The constant
is a closed natural number, hence the resulting function of the degree is
computable without an algorithm for the order of a presented group. This
argument does not compute the order maximum or exhibit its digits.
-/

noncomputable section

namespace GI.CFSG

/-- The degree used internally by those reductions that need the order test. -/
def paddedDegree (d : ℕ) : ℕ := max sporadicOrder d

theorem paddedDegree_ge (d : ℕ) : d ≤ paddedDegree d := le_max_right _ _

theorem paddedDegree_orders (d : ℕ) : sporadicOrder ≤ paddedDegree d := le_max_left _ _

theorem computable_paddedDegree : Computable paddedDegree :=
  FPT.computable_max.comp (Computable.const sporadicOrder) Computable.id

/-- The program and coefficient precede all instances. Only the analysis uses
the padding in the bound. The same program decides the original inputs. -/
theorem uniform_fpt_of_padded (p : RAM.Program) (g : ℕ → ℕ) (c : ℕ)
    (hg : Computable g)
    (run : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (g (paddedDegree (internalDegree r s)) * (n + 2) ^ c)) : UniformFPTGI :=
  uniform_fpt_of_internal p (g ∘ paddedDegree) c (hg.comp computable_paddedDegree) run

end GI.CFSG
