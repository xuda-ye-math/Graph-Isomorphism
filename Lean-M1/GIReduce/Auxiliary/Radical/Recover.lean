import GITheory.Auxiliary.Radical.Current
import GIReduce.Auxiliary.Radical.System

/-!
# Realizing a requested residue and lifting an affine solution

The first construction works in every current subgroup. The second
preserves membership because a pure translation is in its kernel.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

open GI.Position.Batches GI.Auxiliary.Projection

namespace Layer

variable {G : Type*} [Group G] {L : Layer F M} [Finite M] [DecidableEq F]
    {p k n j : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
    (b : Basis (Fin n) F M) (r : Basis (Fin j) F L.matched)

def liftedUnit {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (a : Basis (Fin j) F A) (u : IndexedBasis F B) (π : A →ₐ[F] B)
    (hs : Function.Surjective π) (y : Bˣ) : {z : Aˣ // π z.val = y.val} :=
  ⟨_,liftUnit_correct d a (Coordinates.fromBasis u.2) π y hs⟩

def kernelLift (c : (W M)ˣ) (hc : c.val ∈ L.base) :
    {g // L.internal g ∧ L.image g = c} := by
  have : Finite (W M) := Finite.of_surjective _ (bar_surjective (F := F))
  let v := restrictUnit L.base c hc
  match liftedUnit d r (L.coefficients d b r) L.read L.onto v with
  | ⟨z,he⟩ => exact ⟨L.motionOf z,L.internal_motion z,Units.ext (congrArg Subtype.val he)⟩

namespace Lifts.Current

variable {S : L.Lifts G} (K : S.Current)

def lift (a : G) (c : (W M)ˣ) (h : K.family.allows a c) :
    {g // K.valid a g ∧ L.image g = c} := by
  match kernelLift d b r (c*(L.image (K.choose a))⁻¹) (K.le h) with
  | ⟨z,hz⟩ =>
    have ht : K.valid 1 z := (K.kernel _).mpr ⟨hz.1,by rw [hz.2]; exact h⟩
    exact ⟨z*K.choose a,by simpa only [one_mul] using K.mul ht (K.full a),
      by rw [map_mul,hz.2,inv_mul_cancel_right]⟩

def fix (w : L.V) (hw : L.linear w = L.delta) (t : L.Target) (a : G) (g : L.motions)
    (hg : K.valid a g) (hh : S.hits w a g (t.moved w)) :
    {v // K.valid a v ∧ L.image v = L.image g ∧ t.next v} := by
  have h := (S.hits_iff w t a g hw (K.original hg)).mp hh
  let z := L.remove d b r g t.value
  have he : L.internal z ∧ L.image z = 1 ∧ L.defect (g*z) - t.value ∈ L.lowerSpace :=
    L.remove_correct d b r g t.value h
  have ht : K.valid 1 z := (K.kernel _).mpr
    ⟨he.1,by rw [he.2.1,Units.val_one]; exact K.coeff.one_mem⟩
  exact ⟨g*z,by simpa only [mul_one] using K.mul hg ht,by rw [map_mul,he.2.1,mul_one],
    (t.next_iff _).mpr he.2.2⟩

end Lifts.Current

end Layer

end GI.Auxiliary.Radical
