import GIMachine.Auxiliary.SingleExponential.Central.Choices
import Isomorphism.SingleExponential.Auxiliary.Central.Operators
import Isomorphism.SingleExponential.Auxiliary.Double.Read
import GIMachine.Quartic.Affine.Nonunit.Find

/-!
# Reading a native coordinate and writing a scaled axis

A native coordinate fills one consecutive block of prime residues. The
inverse operation used here places a field element on one specified
axis, filling the other blocks with zeros.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Elimination Module ExtensionRows

namespace Job

variable (j : Job)

abbrev liftSpace : Lifts.Space where
  p := j.p
  F := j.F
  V := j.V
  n := j.n
  positive := Nat.mul_pos j.positive j.positive_degree
  b := j.b

abbrev scalar (c : j.F) := row (Coordinates.fromBasis j.e).tests c

theorem prime_axis (r : Fin j.n) : j.b r = j.e r.modNat • j.q.b r.divNat :=
  (congrArg j.b (finProdFinEquiv.apply_symm_apply r)).symm.trans
    (tower_apply j.e j.q.b r.divNat r.modNat)

theorem axis_residue (c : j.F) (i : Fin j.q.n) (r : Fin j.n) :
    j.b.repr (c • j.q.b i) r =
      if i.val = r.divNat.val then j.e.repr c r.modNat else 0 := by
  have eq := j.vector_coord (c • j.q.b i) r.divNat r.modNat
  rw [show finProdFinEquiv (r.divNat,r.modNat) = r from finProdFinEquiv.apply_symm_apply r,
    map_smul j.q.b.repr,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul] at eq
  simp only [eq,Fin.val_inj]
  split <;> simp

end Job

namespace Read

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Read Γ x)

include h

theorem liftSpace : Lifts.Visible Γ (fun i => (x i).liftSpace) := ⟨h.prime,h.width⟩

theorem coordinate (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (j : ∀ i, Fin (x i).q.n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).scalar ((x i).q.b.repr (v i) (j i))) := by
  let k := fun i => (x i).k
  let r := fun z : Σ i, Fin (k i) => finProdFinEquiv (j z.1,z.2)
  have hr : Num (Γ.bindFin k) (fun z => (r z).val) :=
    (Num.finIndex Γ k).add ((h.extension.liftFin k).mul (hj.liftFin k))
  apply pack_residues (fun i => (x i).e) (fun i => (x i).q.b.repr (v i) (j i)) h.extension
  apply (basis_residue (Γ := Γ.bindFin k) (p := fun z => (x z.1).p) (n := fun z => (x z.1).n)
    (V := fun z => (x z.1).V) (c := fun z => (x z.1).b) (v := fun z => v z.1)
    (r := r) (hv.liftFin k) hr).congr
  exact fun z => (x z.1).vector_coord _ _ _

theorem scaledAxis (c : ∀ i, (x i).F) (hc : Word Γ (fun i => (x i).scalar (c i)))
    (j : ∀ i, Fin (x i).q.n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector (c i • (x i).q.b (j i))) := by
  let n := fun i => (x i).n
  have hi := Num.finIndex Γ n
  have hk := h.extension.liftFin n
  have hl := Atom.Prime.divide hi hk
  have hr := Coeff.residue hi hk
  have hv := basis_residue (Γ := Γ.bindFin n) (p := fun z => (x z.1).p)
    (n := fun z => (x z.1).k) (V := fun z => (x z.1).F)
    (c := fun z => (x z.1).e) (v := fun z => c z.1) (r := fun z => z.2.modNat)
    (hc.liftFin n) hr
  apply pack_residues (fun i => (x i).b) _ h.width
  apply (Coeff.iteEq (hj.liftFin n) hl hv (Coeff.zero _ _)).congr
  exact fun z => ((x z.1).axis_residue _ _ z.2).symm

theorem reference :
    Word Γ (fun i => (x i).vector ((x i).q.b (x i).nativeZero)) := by
  apply (h.scaledAxis (fun _ => 1) h.field.one (fun i => (x i).nativeZero)
    (Num.const _ 0)).congr
  intro i
  rw [one_smul]

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
