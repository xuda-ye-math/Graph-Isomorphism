import GIReduce.Auxiliary.Residue.Physical

/-!
# Checking the first quotient against the two original multipliers

The tests below put q back in its original orientation. The successful
entry is checked on all labels, both modulo the radical and on the
unchanged set of exact solutions.
-/

noncomputable section

namespace GI.Verification.FirstQuotientAudit

open Module GI.Auxiliary.Residue GI.Auxiliary.Common GI.Auxiliary.Projection
open GI.Auxiliary.Common.Regular GI.Position.Batches

variable {F M G H : Type*} [Field F] [Finite M] [Ring M] [Algebra F M]
    [Group G] [Group H] [DecidableEq F]
    {p k s : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

section Fixed

variable {W : Type*} [Ring W] [Algebra F W]
  (E : Family F G M) (B : Family F H M) (u : Mˣ) (π : M →ₐ[F] W)
  {n m l : ℕ} (w : Basis (Fin n) F W) (a : Basis (Fin m) F E.coeff)
  (b : Basis (Fin l) F B.coeff)

omit [Finite M] [DecidableEq F] in
theorem order (x v : Mˣ) :
    π x.val = π (v*u).val ↔ π (v⁻¹*x).val = π u.val := by
  let j := Units.map π.toMonoidHom
  change (j x).val = (j (v*u)).val ↔ (j (v⁻¹*x)).val = (j u).val
  rw [← Units.ext_iff,← Units.ext_iff,map_mul,map_mul,map_inv,inv_mul_eq_iff_eq_mul]

theorem fixed (i : G × H) :
    (E.solve B u π i d w a b).isSome ↔
      ∃ x q, E.allows i.1 x ∧ B.allows i.2 q⁻¹ ∧ π (q*x).val = π u.val := by
  rw [E.solve_iff]
  constructor
  · rintro ⟨x,v,hx,hv,he⟩
    exact ⟨x,v⁻¹,hx,by rwa [inv_inv],(order u π _ _).mp he⟩
  · rintro ⟨x,q,hx,hq,he⟩
    exact ⟨x,q⁻¹,hx,hq,(order u π _ _).mpr (by rwa [inv_inv])⟩

omit [Finite M] in
theorem returned (i : G × H) (x v : Mˣ) (h : E.solve B u π i d w a b = some (x,v)) :
    E.allows i.1 x ∧ B.allows i.2 v ∧ π (v⁻¹*x).val = π u.val := by
  obtain ⟨h₁,h₂,h₃⟩ := E.solve_some B u π i d w a b h
  exact ⟨h₁,h₂,(order u π _ _).mp h₃⟩

end Fixed

variable {V : Type*} [AddCommGroup V] [Module F V] [Finite (RowEnd F V)]
  {R : Regular F V M} {A : Side F G V} {B : Side F H V} {n t : ℕ}
  {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
  {C : Subalgebra F M} {z : Record f g T C}

theorem normalized (r : z.Entry d) :
    let π := Ideal.Quotient.mkₐ F (Ring.jacobson C)
    let a := r.step.base.target
    π a.val = 1 ∧ ∀ i : G × H,
      (∃ x q, (z.source d).allows i.1 x ∧ (z.opposite d).allows i.2 q⁻¹ ∧ π (q*x).val = 1) ∧
      (i ∈ T ↔ ∃ x q, (z.source d).allows i.1 x ∧ (z.opposite d).allows i.2 q⁻¹ ∧ q*x = a) := by
  intro π a
  have ha : π a.val = 1 := r.step.level.normalized
  refine ⟨ha,fun i => ⟨?_,?_⟩⟩
  · obtain ⟨x,v,hx,hv,he⟩ := r.step.level.all i
    exact ⟨x,v⁻¹,hx,by rwa [inv_inv],((order a π _ _).mp he).trans ha⟩
  rw [r.exact]
  constructor
  · rintro ⟨x,hx,hq⟩
    exact ⟨x,(x*a⁻¹)⁻¹,hx,by rwa [inv_inv],by rw [mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩
  · rintro ⟨x,q,hx,hq,he⟩
    have ht : x*a⁻¹ = q⁻¹ := by rw [← he,mul_inv_rev,mul_inv_cancel_left]
    exact ⟨x,hx,ht.symm ▸ hq⟩

theorem restarts [Finite F] (L : Access (G × H) s) (r : Record.Ready f g T) :
    (Record.firstQuotient d L r).visits ≤ t+1 :=
  Record.first_bound d L r

def computed (r : z.Entry d) (i : G × H) {l : ℕ}
    (w : Basis (Fin l) F (C ⧸ Ring.jacobson C)) :
    Record.Witness (R := R) (A := A) (B := B) (Record.residueMap C) i r.step.base.target :=
  z.recoverPair d _ w i _ (r.step.level.all i)

theorem physical (r : z.Entry d) (i : G × H)
    (v : Record.Witness (R := R) (A := A) (B := B) (Record.residueMap C) i r.step.base.target) :
    push (push R.x (A.matrix (i.1,v.a))) (B.matrix (i.2,v.b)) =
       R.read (v.q.val.val * v.x.val.val) ∧
    Record.residueMap C (v.q.val * v.x.val) = 1 := by
  exact ⟨Regular.reverse g.support v.first v.second,v.congruence.trans r.step.level.normalized⟩

#print axioms computed
#print axioms physical
#print axioms Commutant.semisimple
#print axioms fixed
#print axioms returned
#print axioms normalized
#print axioms restarts
#print axioms Commutant.double
#print axioms Commutant.invariant
#print axioms Family.spatial_iff
#print axioms Family.not_right
#print axioms Record.firstQuotient

end GI.Verification.FirstQuotientAudit
