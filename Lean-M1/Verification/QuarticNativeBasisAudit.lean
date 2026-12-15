import GIMachine.Quartic.Affine.Scalars.Basis

/-!
# Computing the native rank and an ordered native basis

The selection predicate reads only the suffix of the original list.
The span test expands that suffix in the displayed commutant basis.
-/

open GI.FiniteAlgebra.ExtensionRows GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine

#print axioms expand_length
#print axioms expand_span
#print axioms select_spec
#print axioms basis_gens
#print axioms Elimination.drop_rows
#print axioms Elimination.select_rows
#print axioms ScalarSpace.expand
#print axioms ScalarSpace.basis
#print axioms Data.nativeSpace
#print axioms Data.nativeBasis
#print axioms Data.nativeRank
