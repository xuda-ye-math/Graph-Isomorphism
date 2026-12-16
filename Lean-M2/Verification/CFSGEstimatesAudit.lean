import GITheory.FPT.Estimates
import GITheory.FPT.Height
import GITheory.FPT.Outer
import GITheory.FPT.Uniform
import GITheory.FPT.Volume

/-!
# Public boundaries of the local classification consequences

Print the statements as well as their kernel dependencies. In particular the
classification hypothesis is an argument of each family theorem. No external
order computation or exhaustive-table certificate is assumed.
-/

namespace GI.Verification.Catalog

#check CFSG.outer_order
#check CFSG.outer_estimates
#check CFSG.volume_cases
#check CFSG.classified_volume
#check CFSG.small_volume
#check CFSG.vector_aut
#check CFSG.uniform_fpt_of_padded

example : CFSG →
    ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ∀ d : ℕ, EmbedsSym d T → Nat.card (Simple.Outer T) ≤ d ^ CFSG.Scale.outerPower :=
  CFSG.outer_order

example : ∀ {s : Scales} {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T], CFSG → CFSG.sporadicOrder ≤ s.d → EmbedsSym s.d T →
      ¬ Simple.NaturalAlternating T → Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  @CFSG.vector_aut

#print axioms CFSG.Scale.order_le
#print axioms CFSG.outer_order
#print axioms CFSG.outer_estimates
#print axioms CFSG.classified_volume
#print axioms CFSG.small_volume
#print axioms CFSG.vector_aut
#print axioms CFSG.vector_aut_log
#print axioms CFSG.aut
#print axioms CFSG.aut_of_le
#print axioms CFSG.aut_power
#print axioms CFSG.computable_paddedDegree
#print axioms CFSG.uniform_fpt_of_padded

end GI.Verification.Catalog
