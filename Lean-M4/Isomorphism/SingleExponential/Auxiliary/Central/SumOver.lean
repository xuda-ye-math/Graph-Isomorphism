import Isomorphism.SingleExponential.Auxiliary.Central.Spaces

/-!
# Arbitrary vectors in the test domain

Read one coefficient of a vector, assemble all coefficients in order,
or sum a family of visible vectors. The latter operation sums each
coefficient in the native field.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I : α → Type} [∀ i, Fintype (I i)] {a : ∀ i, Axes (I i)}

namespace Axes.Visible

variable (h : Visible Γ K a)
include h

theorem value (v : ∀ i, I i → (K i).F)
    (hv : Word Γ (fun i => ((a i).vectors (K i)).vector (v i)))
    (x : ∀ i, I i) (hx : Num Γ (fun i => ((a i).number (x i)).val)) :
    Word Γ (fun i => (K i).scalar (v i (x i))) := by
  apply (h.vectors.coordinate v hv (fun i => (a i).number (x i)) hx).congr
  intro i
  rw [Axes.component,Axes.atIndex,Equiv.symm_apply_apply]

theorem write (v : ∀ i, I i → (K i).F)
    (hv : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x : ∀ z, I (e z), Num Δ (fun z => ((a (e z)).number (x z)).val) →
      Word Δ (fun z => (K (e z)).scalar (v (e z) (x z)))) :
    Word Γ (fun i => ((a i).vectors (K i)).vector (v i)) := by
  let n := fun i => (a i).size
  let j := fun z : Σ i, Fin (n i) => (a z.1).atIndex z.2
  have t : Num (Γ.bindFin n) (fun z => ((a z.1).number (j z)).val) :=
    (Num.finIndex Γ n).congr fun z => congrArg Fin.val ((a z.1).number.apply_symm_apply z.2).symm
  apply h.vectors.assemble
  apply (hv (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ j t).congr
  exact fun z => congrArg (K z.1).scalar ((a z.1).component (K z.1) _ _).symm

end Axes.Visible

theorem Native.Visible.sumOver {x : ∀ i, Native (K i)}
    (h : Native.Visible Γ x) (t : Axes.Visible Γ K a)
    (v : ∀ i, I i → (x i).V)
    (hv : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ z, I (e z), Num Δ (fun z => ((a (e z)).number (j z)).val) →
      Word Δ (fun z => (x (e z)).vector (v (e z) (j z)))) :
    Word Γ (fun i => (x i).vector (∑ j, v i j)) := by
  let n := fun i => (x i).m
  let w := fun (z : Σ i, Fin (n i)) j => (x z.1).basis.repr (v z.1 j) z.2
  apply h.assemble
  have b : Word (Γ.bindFin n) (fun z => (K z.1).scalar (∑ j, w z j)) := by
    apply (t.liftFin n).sumScalars w
    intro β Δ e r j hj
    have y := hv (e := Sigma.fst ∘ e) (Δ := Δ)
      ⟨r.port ∘ some,fun k z => r.value (some k) z⟩ j hj
    exact ((h.liftFin n).pull e r.port r.value).coordinate _ y
      (fun z => (e z).2) ((Num.finIndex Γ n).pull e r.port r.value)
  apply b.congr
  intro z
  exact congrArg (K z.1).scalar (map_sum ((x z.1).basis.coord z.2) (v z.1) Finset.univ).symm

end GI.RAM.Auxiliary.SingleExponential.Lifts
