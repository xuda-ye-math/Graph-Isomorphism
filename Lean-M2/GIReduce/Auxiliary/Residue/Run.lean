import GIReduce.Auxiliary.Residue.Entry

/-!
# First quotient with all strict restarts

The successful branch returns the last history and its certified entry.
Every other branch gives emptiness, a proper vector problem or one
ordinary proper restriction on the original label set.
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

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

variable {s : ℕ} (L : Access (G × H) s)

abbrev Success (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H)) :=
  Σ r : Ready f g T, r.2.val.Entry d

abbrev Stop (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H)) (s : ℕ) :=
  Success d f g T ⊕ Restriction (· ∈ T) s

variable [Finite F]

def advance : Visit f g T (Stop d f g T s) := fun r =>
  match r.2.val.visit d L r.2.property with
  | .enter z => .inl (.inl ⟨r,z⟩)
  | .proper v => .inl (.inr v)
  | .restart w => .inr w

def firstQuotient (r : Ready f g T) := by
  let := Module.Finite.of_basis f.common
  exact drive (advance d L) r

theorem first_bound (r : Ready f g T) : (firstQuotient d L r).visits ≤ t+1 :=
  (firstQuotient d L r).bound

end Record

end GI.Auxiliary.Common.Regular
