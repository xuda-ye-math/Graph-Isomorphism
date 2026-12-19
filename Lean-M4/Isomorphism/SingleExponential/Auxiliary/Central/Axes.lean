import GIMachine.Auxiliary.SingleExponential.Central.Axes
import Isomorphism.SingleExponential.Auxiliary.Central.Canonical
import Isomorphism.SingleExponential.Auxiliary.Central.Maps

/-!
# Matrix operations with a variable tensor index

Entry formulas use only the numbers of the two indices. Assembly
introduces the prime coefficient index and uses the given multiplication
table. All further operations use ordinary prime linear algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

namespace Axes

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {K : α → Ground} {I : α → Type} {a : ∀ i, Axes (I i)}

structure Visible (Γ : Formula.Context α) (K : α → Ground) (a : ∀ i, Axes (I i)) : Prop where
  field : Nonunit.Visible Γ (fun i => (K i).e)
  size : Num Γ (fun i => (a i).size)

namespace Visible

variable (h : Visible Γ K a)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => K (e i)) (fun i => a (e i)) :=
  ⟨h.field.weaken (e := e) ⟨r,hr⟩,h.size.pull e r hr⟩

theorem liftFin (m : α → ℕ) :
    Visible (Γ.bindFin m) (fun z => K z.1) (fun z => a z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem product {J : α → Type} {b : ∀ i, Axes (J i)}
    (r : Visible Γ K b) : Visible Γ K (fun i => (a i).product (b i)) :=
  ⟨h.field,h.size.mul r.size⟩

variable [∀ i, Fintype (I i)]

theorem vectors : Native.Visible Γ (fun i => (a i).vectors (K i)) := ⟨h.field,h.size⟩

variable [∀ i, Nonempty (I i)]

theorem space : Lifts.Visible Γ (fun i => ((a i).vectors (K i)).liftSpace (a i).positive) :=
  h.vectors.liftSpace (fun i => (a i).positive)

variable [∀ i, DecidableEq (I i)]

theorem read (M : ∀ i, GL (I i) (K i).F)
    (hM : Word Γ (fun i => (a i).encode (K i) (M i)))
    (r s : ∀ i, I i)
    (hr : Num Γ (fun i => ((a i).number (r i)).val))
    (hs : Num Γ (fun i => ((a i).number (s i)).val)) :
    Word Γ (fun i => (K i).scalar (M i (r i) (s i))) := by
  have b := h.vectors.axis (fun i => (a i).number (r i)) hr
  have v := h.space.opEval (fun i => Central.Rows.action (M i)) hM
    (fun i => ((a i).vectors (K i)).basis ((a i).number (r i))) b
  exact (h.vectors.coordinate _ v (fun i => (a i).number (s i)) hs).congr fun i =>
    congrArg (K i).scalar ((a i).value (K i) (M i) (r i) (s i))

theorem make (M : ∀ i, GL (I i) (K i).F)
    (f : ∀ {β : Type} (Δ : Formula.Context β) (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ k i, Δ.val (r k) i = Γ.val k (e i)) → ∀ x y : ∀ i, I (e i),
      Num Δ (fun i => ((a (e i)).number (x i)).val) →
      Num Δ (fun i => ((a (e i)).number (y i)).val) →
      Word Δ (fun i => (K (e i)).scalar (M (e i) (x i) (y i)))) :
    Word Γ (fun i => (a i).encode (K i) (M i)) := by
  let n := fun i => (a i).size * (K i).k
  let m := fun z : Σ i, Fin (n i) => (a z.1).size
  let p := fun z : Σ i, Fin (n i) => (a z.1).atIndex z.2.divNat
  let q := fun z : Σ i, Fin (m i) => (a z.1.1).atIndex z.2
  have c := h.liftFin n
  have idx := Num.finIndex Γ n
  have hx : Num (Γ.bindFin n) (fun z => ((a z.1).number (p z)).val) := by
    apply (Atom.Prime.divide idx c.field.size).congr
    intro z
    simp only [p,atIndex,Equiv.apply_symm_apply]
    rfl
  have hy : Num ((Γ.bindFin n).bindFin m) (fun z => ((a z.1.1).number (q z)).val) := by
    apply (Num.finIndex _ m).congr
    intro z
    simp only [q,atIndex,Equiv.apply_symm_apply]
  have hv := f ((Γ.bindFin n).bindFin m) (fun z => z.1.1)
    (fun i => some (some i)) (fun _ _ => rfl) (fun z => p z.1) q (hx.liftFin m) hy
  have hr := c.field.entry (fun z => z.2.modNat) (Coeff.residue idx c.field.size)
  apply h.space.opPack (fun i => asEquiv (Central.Rows.action (M i)))
  apply c.vectors.assemble
  apply ((c.field.liftFin m).mul (fun z => (K z.1.1).e z.1.2.modNat)
    (fun z => M z.1.1 (p z.1) (q z)) (hr.liftFin m) hv).congr
  intro z
  exact congrArg (K z.1.1).scalar ((a z.1.1).entry (K z.1.1) (M z.1.1) z.1.2 z.2).symm

theorem one : Word Γ (fun i => (a i).encode (K i) 1) :=
  h.space.opOne.congr fun i => by simp only [encode,map_one]

theorem mul (M N : ∀ i, GL (I i) (K i).F)
    (hM : Word Γ (fun i => (a i).encode (K i) (M i)))
    (hN : Word Γ (fun i => (a i).encode (K i) (N i))) :
    Word Γ (fun i => (a i).encode (K i) (M i * N i)) :=
  (h.space.opMul (fun i => Central.Rows.action (M i))
    (fun i => Central.Rows.action (N i)) hM hN).congr fun i => by simp only [encode,map_mul]

theorem inv (M : ∀ i, GL (I i) (K i).F)
    (hM : Word Γ (fun i => (a i).encode (K i) (M i))) :
    Word Γ (fun i => (a i).encode (K i) (M i)⁻¹) :=
  (h.space.opInv (fun i => Central.Rows.action (M i)) hM).congr fun i =>
    by simp only [encode,map_inv]

theorem scalar (c : ∀ i, (K i).Fˣ) (hc : Word Γ (fun i => (K i).scalar (c i).val)) :
    Word Γ (fun i => (a i).encode (K i) (Matrix.GeneralLinearGroup.scalar _ (c i))) := by
  apply (h.vectors.scalarMatrix (fun i => (a i).positive) c hc).congr
  intro i
  apply congrArg ((a i).vectors (K i)).op
  apply Units.ext
  apply row_ext
  intro v
  exact (Central.apply_scale 1 (c i) v).trans (Central.Rows.scalar (c i) v).symm

end Visible

end Axes

end GI.RAM.Auxiliary.SingleExponential.Lifts
