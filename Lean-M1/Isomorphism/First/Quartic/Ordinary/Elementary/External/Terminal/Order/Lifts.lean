import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Matrices

/-!
# Passing ambient operators to the mixed comparison

Only the projective class of a local matrix matters to the line test.
The witnesses chosen here occur in a specification. Every coefficient
that the program actually reads comes from the measured ambient matrix.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

namespace MixedMatrix

variable (x : Cell)

abbrev Iso := x.V ≃ₗ[x.F] x.V

def Correct (j : Fin x.D.ambient.length) (A : Iso x) :=
  ∃ c : x.Fˣ, ∀ y, A y = (c : x.F) • x.D.model.act (x.D.ambient.get j) y

theorem witness {U : Type} (q : U → x.V) (T : U → U)
    (j : Fin x.D.ambient.length)
    (h : ∃ c : x.Fˣ, ∀ y, q (T y) =
      (c : x.F) • x.D.model.act (x.D.ambient.get j) (q y)) :
    ∃ A : Iso x, (∀ y, q (T y) = A (q y)) ∧ Correct x j A := by
  obtain ⟨c,hc⟩ := h
  exact ⟨(x.D.model.act (x.D.ambient.get j)).trans (LinearEquiv.smulOfUnit c),
    hc,c,fun _ => rfl⟩

theorem family {α : Type} {Γ : Context α} (x : α → Cell)
    (B : ∀ i, Fin (x i).D.ambient.length → Iso (x i) → Prop)
    (ok : ∀ i j, ∃ A, B i j A ∧ Correct (x i) j A)
    (showMatrix : ∀ A : ∀ i, Fin (x i).D.ambient.length → Iso (x i),
      (∀ i j, B i j (A i j)) →
      Matrices (Γ.bindFin fun i => (x i).D.ambient.length) (x ∘ Sigma.fst)
        (fun a => A a.1 a.2)) :
    Lifts Γ x := by
  choose A valid same using ok
  exact ⟨A,same,showMatrix A valid⟩

end MixedMatrix

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

abbrev Index := Fin (z.evalCell r).D.ambient.length

def Agrees (j : z.Index r) (T : z.Operator) : Prop :=
  ∃ A : z.LinearAt r, z.Induces r T A ∧ MixedMatrix.Correct (z.evalCell r) j A

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val))

omit [∀ i, Nontrivial (z i).M.V] in
include w in
theorem Shown.atColumn (n : α → ℕ) :
    Shown (Γ.bindFin n) (fun a => z a.1) :=
  w.pull Sigma.fst some (fun _ _ => rfl)

include w hr

theorem Shown.fromAmbient (T : ∀ i, (z i).Index (r i) → (z i).Operator)
    (ok : ∀ i j, (z i).Agrees (r i) j (T i j))
    (ht : Spectral.Table (Γ.bindFin fun i => ((z i).evalCell (r i)).D.ambient.length)
      (fun a => (z a.1).C.scalarBasis) (fun a => (z a.1).M.fourthRows)
      (fun a => LinearMap.toMatrixAlgEquiv (z a.1).M.ambientFourthBasis (T a.1 a.2))) :
    Lifts Γ (fun i => (z i).evalCell (r i)) := by
  refine MixedMatrix.family (fun i => (z i).evalCell (r i))
    (fun i j => (z i).Induces (r i) (T i j)) ok ?_
  intro A hA
  let m := fun i => ((z i).evalCell (r i)).D.ambient.length
  exact (w.atColumn m).matrices (fun a => r a.1) (hr.liftFin m)
    (fun a => T a.1 a.2) ht (fun a => A a.1 a.2) (fun a => hA a.1 a.2)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
