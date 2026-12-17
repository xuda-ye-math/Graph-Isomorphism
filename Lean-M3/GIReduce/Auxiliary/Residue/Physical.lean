import GIReduce.Auxiliary.Residue.Run

/-!
# Computing actual physical units over a quotient witness

Prescribe each unit in the common algebra and solve one cyclic equation
on the original vector space. This also works after any history change.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open GI.Position.Batches Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {n t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    [Finite M] {C : Subalgebra F M}

variable [DecidableEq F] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F)

namespace Endpoint

variable (f : R.Endpoint A n t) (i : G) (u : Mˣ)

def recoverUnit : Option A.coeffˣ :=
  cyclicUnit d f.coeff.2 (Coordinates.fromBasis f.vector) (push R.x (A.action i)) (R.read u.val)

omit [Finite M] in
theorem recover_iff : (f.recoverUnit d i u).isSome ↔ R.Label A i u := by
  rw [recoverUnit,cyclicUnit_iff,cyclicRows_iff]
  rfl

omit [Finite M] in
theorem recover_valid {a : A.coeffˣ} (h : f.recoverUnit d i u = some a) :
    R.Rel A (i,a) u := by
  have e := cyclicUnit_correct d f.coeff.2 (Coordinates.fromBasis f.vector)
    (push R.x (A.action i)) (R.read u.val)
  unfold recoverUnit at h
  rw [h] at e
  exact e

def actual (h : R.Label A i u) := (f.recoverUnit d i u).get ((f.recover_iff d i u).mpr h)

omit [Finite M] in
theorem actual_eq (h : R.Label A i u) : R.Rel A (i,f.actual d i u h) u :=
  f.recover_valid d i u (Option.some_get _).symm

end Endpoint

namespace Record

variable [Finite (RowEnd F V)] (z : Record f g T C)
    {W : Type*} [Ring W] [Algebra F W] (π : C →ₐ[F] W)
    {l : ℕ} (w : Basis (Fin l) F W) (i : G × H) (u : Cˣ)

structure Witness where
  x : Cˣ
  q : Cˣ
  a : A.coeffˣ
  b : B.coeffˣ
  first : R.Rel A (i.1,a) (Regular.inside C x)
  second : R.flip.Rel B (i.2,b) (turn (Regular.inside C q))
  congruence : π (q*x).val = π u.val

omit [Finite (RowEnd F V)] [Finite M] [DecidableEq F] in
theorem product_eq {x y : Cˣ} (h : π x.val = π (y*u).val) :
    π (y⁻¹*x).val = π u.val := by
  rw [Units.val_mul,map_mul,h,← map_mul,← Units.val_mul,inv_mul_cancel_left]

def physical (v : Cˣ × Cˣ) (hx : (z.source d).allows i.1 v.1)
    (hy : (z.opposite d).allows i.2 v.2) (he : π v.1.val = π (v.2*u).val) :
    Witness (R := R) (A := A) (B := B) π i u :=
  ⟨v.1,v.2⁻¹,_,_,f.actual_eq d _ _ ((z.source_iff d _ _).mp hx),
    g.actual_eq d _ _ ((z.opposite_iff d _ _).mp hy),product_eq π u he⟩

def certifiedPair (E : Family F G C) (D : Family F H C)
    {e₁ e₂ : ℕ} (a : Basis (Fin e₁) F E.coeff) (b : Basis (Fin e₂) F D.coeff)
    (h : E.congruent D π u i) :
    {v : Cˣ × Cˣ // E.allows i.1 v.1 ∧ D.allows i.2 v.2 ∧ π v.1.val = π (v.2*u).val} := by
  have ht := (E.solve_iff D u π i d w a b).mpr h
  exact ⟨_, E.solve_some D u π i d w a b (Option.some_get ht).symm⟩

def recoverPair (h : (z.source d).congruent (z.opposite d) π u i) :
    Witness (R := R) (A := A) (B := B) π i u := by
  match certifiedPair d π w i u (z.source d) (z.opposite d)
      (z.firstBasis d).2 (z.secondBasis d).2 h with
  | ⟨v, hv⟩ => exact z.physical d π i u v hv.1 hv.2.1 hv.2.2

end Record

end GI.Auxiliary.Common.Regular
