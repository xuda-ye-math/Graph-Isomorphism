import GIReduce.Table.Fixed.Prefix.Service
import GITheory.Group.Classical.Remaining

/-!
# The table reduction under a single structural assumption

The group hypothesis excludes alternating, PSL, PSp and paired linear
families as well as orders up to a chosen polynomial in the degree. The table reduction has no other
algorithm parameter. It returns a dialogue over the original group.
Its correctness requires good intersection answers only on requests
actually issued. Prices concern the dialogue and local charges.
-/

namespace GI.Tables.Residual

open Fixed

def exponent (b a : ℕ) := max ((max 128 b)^2) (max 64 (max 17408 a))

def rates (r : Rates) (b a : ℕ) :=
  PrimitiveCost.rates (Prefix.finalRates r (exponent b a)) 10

variable {d b a : ℕ} (r : Rates) (hd : 5 ≤ d) (aut : Simple.RemainingAut.{0} d b a)

def solver : PrimitiveService (Prefix.finalRates r (exponent b a)) d 10 :=
  Prefix.service r hd aut.aut

theorem primitive_verified : (solver r hd aut).Correct ∧ (solver r hd aut).Priced :=
  ⟨Prefix.service_correct r hd aut.aut,Prefix.service_priced r hd aut.aut⟩

def algorithm : Reduction (rates r b a) d :=
  (solver r hd aut).reduction (by omega)

theorem verified : (algorithm r hd aut).Correct ∧ (algorithm r hd aut).Priced :=
  ⟨(solver r hd aut).reduction_correct _ (primitive_verified r hd aut).1,
   (solver r hd aut).reduction_priced _ (primitive_verified r hd aut).2⟩

end GI.Tables.Residual
