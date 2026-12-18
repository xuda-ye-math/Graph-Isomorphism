import Isomorphism.SingleExponential.Auxiliary.Central.Coordinates

/-!
# Removing the scalar of a visible lift

Find the pivot by testing native coordinates for zero. To divide the
matrix by the pivot, invert the matrix for multiplication by this field
element. This uses the given field table and ordinary prime elimination.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Read

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Read Γ x)

include h

theorem nativeLead (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (hn : ∀ i, v i ≠ 0) :
    Word Γ (fun i => (x i).scalar (Central.lead (x i).q.b (v i) (hn i)).val) := by
  let n := fun i => (x i).q.n
  let r := fun i => Central.pivot (x i).q.b (v i) (hn i)
  let good := fun i j => (x i).q.b.repr (v i) j ≠ 0
  have hc := coordinate (x := fun z : Σ i, Fin (n i) => x z.1) (h.liftFin n)
    (fun z => v z.1) (hv.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have ht := bit_not (Nonunit.is_zero (Γ := Γ.bindFin n)
    (fun z => Coordinates.fromBasis (x z.1).e)
    (fun z => (x z.1).q.b.repr (v z.1) z.2) hc)
  have hr := firstFin h.native (p := good) ht r
    (fun i => Central.nonzero _ _ _) (fun i j hj hne => hne (Central.first _ _ _ hj))
  exact h.coordinate v hv r hr

theorem scaledBasis (c : ∀ i, (x i).F) (hc : Word Γ (fun i => (x i).scalar (c i)))
    (j : ∀ i, Fin (x i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector (c i • (x i).b (j i))) := by
  have hr := h.field.entry (fun i => (j i).modNat) (Coeff.residue hj h.extension)
  have hp := h.field.mul c (fun i => (x i).e (j i).modNat) hc hr
  apply (h.scaledAxis _ hp (fun i => (j i).divNat) (Atom.Prime.divide hj h.extension)).congr
  intro i
  rw [(x i).prime_axis,mul_smul]

theorem scalarMatrix (c : ∀ i, (x i).Fˣ) (hc : Word Γ (fun i => (x i).scalar (c i).val)) :
    Word Γ (fun i => (x i).op (Model.scale (c i) 1)) := by
  let n := fun i => (x i).n
  have hv := scaledBasis (x := fun z : Σ i, Fin (n i) => x z.1) (h.liftFin n)
    (fun z => (c z.1).val) (hc.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply h.liftSpace.opPack (fun i => asEquiv (Model.scale (c i) 1))
  apply hv.congr
  intro z
  exact congrArg (x z.1).vector (Central.apply_scale 1 (c z.1) ((x z.1).b z.2)).symm

theorem canonical (u : ∀ i, (x i).liftSpace.operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (Central.canon (x i).q.b (x i).nativeZero (u i))) := by
  let c := fun i => Central.multiplier (x i).q.b (x i).nativeZero (u i)
  have hv := h.liftSpace.opEval u hu (fun i => (x i).q.b (x i).nativeZero) h.reference
  have hc := h.nativeLead _ hv (fun i => Central.moving _ _ _)
  have hi := h.liftSpace.opInv (fun i => Model.scale (c i) 1) (h.scalarMatrix c hc)
  apply (h.liftSpace.opMul _ u hi hu).congr
  intro i
  simp only [Central.canon,Model.scale,c,mul_one,map_inv]

theorem matched (g : ∀ i, (x i).G) (u : ∀ i, (x i).liftSpace.operators)
    (hg : ∀ i, Model.Matches (x i).q.P.D.action (g i) (u i))
    (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op ((x i).choice.matrix (g i))) :=
  (h.canonical u hu).congr fun i =>
    congrArg (x i).op (Central.canonical _ _ _ _ (x i).q.P.D.one _ (hg i))

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
