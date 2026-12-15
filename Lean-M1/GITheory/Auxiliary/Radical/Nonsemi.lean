import GITheory.Auxiliary.Radical.Invariant
import GITheory.Auxiliary.Radical.Normalize

/-!
# A strict left ideal that every normalized lift must preserve

The subalgebra may be the first residue algebra or a later restriction.
Only the invariance of the current algebra is needed.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Obstruction

variable (C : Subalgebra F M)

theorem left (a : M) {x : M} (hx : x ∈ space C) : a*x ∈ space C := by
  refine Submodule.mul_induction_on (C := fun z => a*z ∈ space C)
    (show x ∈ (⊤ : Submodule F M) * radical C from hx) ?_ ?_
  · intro u _ v hv
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul Submodule.mem_top hv
  · intro u v hu hv
    rw [mul_add]
    exact Submodule.add_mem _ hu hv

def ideal : Ideal M where
  carrier := space C
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a _ hx := left C a hx

theorem descent [Finite M] [IsSemisimpleRing M] (hr : Ring.jacobson C ≠ ⊥) :
    ¬ (ideal C).IsTwoSided ∧ ∀ u : Mˣ, Normalizes C u →
      (space C).map (LinearMap.mulRight F u.val) = space C := by
  refine ⟨?_,fun _ hn => forced hn⟩
  intro h
  obtain ⟨x,hx,y,hy⟩ := not_right C hr
  exact hy ((ideal C).mul_mem_right y hx)

end Obstruction

end GI.Auxiliary.Radical
