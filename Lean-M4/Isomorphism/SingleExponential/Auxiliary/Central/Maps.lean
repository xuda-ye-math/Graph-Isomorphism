import Isomorphism.SingleExponential.Auxiliary.Central.Sum

/-!
# Evaluating and assembling rectangular maps

The row at a prime basis index is the image of that vector. Restriction
to the prime field uses additivity, so the same representation works
for native maps between spaces with different ordered bases.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open First.Quartic.Inflation.Affine.Mixed

namespace Native

variable {K : Ground} (x y : Native K)

abbrev table (f : x.V → y.V) :=
  rows y.columns ((List.finRange x.n).map fun i => f (x.b i))

def linear (f : x.V →ₗ[K.F] y.V) : x.V →ₗ[ZMod K.p] y.V where
  toAddHom := f.toAddHom
  map_smul' := ZMod.map_smul f.toAddMonoidHom

theorem table_rows (f : x.V →ₗ[K.F] y.V) :
    x.table y f = rows y.columns ((Coordinates.fromBasis x.b).gens.map (x.linear y f)) := by
  simp only [table,Coordinates.fromBasis,List.map_map,Function.comp_def]
  rfl

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {L : α → Ground}
    {a b : ∀ i, Native (L i)} (h : Visible Γ a) (r : Visible Γ b)

include h

theorem basis (j : ∀ i, Fin (a i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (a i).vector ((a i).b (j i))) :=
  Nonunit.basis_row (fun i => (a i).b) j h.prime h.width hj

theorem all :
    Word (Γ.bindFin fun i => (a i).n) (fun z => (a z.1).vector ((a z.1).b z.2)) :=
  (h.liftFin (fun i => (a i).n)).basis Sigma.snd (Num.finIndex Γ (fun i => (a i).n))

theorem pack (f : ∀ i, (a i).V → (b i).V)
    (hf : Word (Γ.bindFin fun i => (a i).n)
      (fun z => (b z.1).vector (f z.1 ((a z.1).b z.2)))) :
    Word Γ (fun i => (a i).table (b i) (f i)) := by
  apply (Standard.columns (fun i => (a i).b) h.width (fun i => (b i).columns) f hf).congr
  intro i
  simp only [table,Coordinates.fromBasis,List.map_map,Function.comp_def]

include r

theorem eval (f : ∀ i, (a i).V →ₗ[(L i).F] (b i).V)
    (hf : Word Γ (fun i => (a i).table (b i) (f i)))
    (v : ∀ i, (a i).V) (hv : Word Γ (fun i => (a i).vector (v i))) :
    Word Γ (fun i => (b i).vector (f i (v i))) :=
  Operators.eval (fun i => Coordinates.fromBasis (a i).b) (fun i => (b i).columns)
    (fun i => (a i).linear (b i) (f i)) v h.prime
    (Nonunit.basis_width (fun i => (a i).b) h.width)
    (Nonunit.basis_width (fun i => (b i).b) r.width)
    (Nonunit.basis_rows (fun i => (a i).b) h.prime h.width)
    (hf.congr fun i => (a i).table_rows (b i) (f i)) hv

end Visible

end Native

end GI.RAM.Auxiliary.SingleExponential.Lifts
