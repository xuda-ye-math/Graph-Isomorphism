import GIReduce.Auxiliary.Residue.Coefficients
import GIReduce.Auxiliary.Residue.Pass
import GIReduce.Auxiliary.Common.Driver

/-!
# A complete first-quotient visit on a balanced history

The three outcomes retain the original label set. A failed ordinary test
returns a short proper cover. A radical obstruction executes the entire
strict descent, including both history updates. A successful visit gives
a normalized target and all labels in the first layer.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open GI.Position.Batches Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {n t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    [Finite M] {C : Subalgebra F M}

namespace Record

variable (z : Record f g T C)

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

abbrev residueMap (C : Subalgebra F M) := Ideal.Quotient.mkₐ F (Ring.jacobson C)

structure Entry where
  step : (z.source d).Passed (z.opposite d) z.unit (residueMap C)
  exact : ∀ i, i ∈ T ↔ (z.source d).equation (z.opposite d) step.base.target i

inductive Next (s : ℕ) where
  | enter (z' : z.Entry d)
  | proper (r : Restriction (· ∈ T) s)
  | restart (r : Restart f g T C)

variable [Finite F] {s : ℕ} (L : Access (G × H) s)

def visit (h : Balanced f.support g.support C) : z.Next d s := by
  let w := (Computed.semisimple z.current.2 d).2
  have hs := Ideal.Quotient.mkₐ_surjective F (Ring.jacobson C)
  have : Finite (C ⧸ Ring.jacobson C) := Finite.of_surjective _ hs
  have ht := z.spans d h
  match (z.source d).pass (z.opposite d) z.unit (residueMap C) ht.1 ht.2 hs L d w
      (z.firstBasis d).2 (z.secondBasis d).2 with
  | .full v => exact .enter ⟨v,fun i => (z.translates d i).trans (v.exact i).symm⟩
  | .proper v => exact .proper (v.weaken fun i => (z.translates d i).mp)
  | .smaller o =>
    exact .restart (z.descend (residueMap C) d hs (Coordinates.fromBasis w)
      o.left o.right o.proper (z.obstacle d _ o))

omit [Finite F] [Finite (RowEnd F V)] in
theorem residue_size : (Computed.semisimple z.current.2 d).1 ≤ t :=
  (Computed.semisimple_size _ _).trans z.width

end Record

end GI.Auxiliary.Common.Regular
