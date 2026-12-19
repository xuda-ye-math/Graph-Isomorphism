import Isomorphism.SingleExponential.Auxiliary.Central.Twist
import GITheory.Auxiliary.SingleExponential.Central.Entries

/-!
# Tensor coordinates on the machine

Projection uses the actual dimensions of the two numbered bases.
Placing a local operator requires only a test of the unchanged
positions. Moving a position may also exchange its two blocks.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central First.Quartic.LabelScheme

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {m n : α → ℕ}

variable {K : α → Ground} (h : Nonunit.Visible Γ (fun i => (K i).e))

namespace Axes.Visible

variable {I J : α → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    (g : Visible Γ K b) (s : ∀ i, I i × J i)
    (hs : Num Γ (fun i => (((a i).product (b i)).number (s i)).val))

include g hs

theorem first : Num Γ (fun i => ((a i).number (s i).1).val) := by
  apply (Atom.Prime.divide hs g.size).congr
  intro i
  let z := ((a i).number (s i).1,(b i).number (s i).2)
  exact congrArg (fun x => x.1.val) (finProdFinEquiv.symm_apply_apply z)

theorem second : Num Γ (fun i => ((b i).number (s i).2).val) := by
  apply (Coeff.residue hs g.size).congr
  intro i
  let z := ((a i).number (s i).1,(b i).number (s i).2)
  exact congrArg (fun x => x.2.val) (finProdFinEquiv.symm_apply_apply z)

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)]

omit hs in
theorem tensor (f : Visible Γ K a) (A : ∀ i, GL (I i) (K i).F) (B : ∀ i, GL (J i) (K i).F)
    (hA : Word Γ (fun i => (a i).encode (K i) (A i)))
    (hB : Word Γ (fun i => (b i).encode (K i) (B i))) :
    Word Γ (fun i => ((a i).product (b i)).encode (K i) (Tensor.two (A i,B i))) := by
  apply (f.product g).make
  intro β Δ e r hr x y hx hy
  have p := f.pull e r hr
  have q := g.pull e r hr
  have ha := p.read _ (hA.pull e r hr) (fun i => (x i).1) (fun i => (y i).1)
    (q.first x hx) (q.first y hy)
  have hb := q.read _ (hB.pull e r hr) (fun i => (x i).2) (fun i => (y i).2)
    (q.second x hx) (q.second y hy)
  exact p.field.mul _ _ ha hb

end Axes.Visible

theorem Component.turn {x : ∀ i, Index (Fin (n i))} (hx : Component Γ x)
    (u : ∀ i, MulAut (alternatingGroup (Fin (n i))))
    (hu : Num Γ (fun i => bit (u i = 1))) :
    Component Γ (fun i => turning (u i) (x i)) := by
  classical
  have turn (i) : turning (u i) (x i) =
      ((x i).1,if ¬u i = 1 then !(x i).2 else (x i).2) := by
    by_cases e : u i = 1 <;> simp [e,turning,Block.exchange]
  simp_rw [turn]
  exact ⟨hx.subset,hx.block.switch _ (bit_not hu)⟩

namespace Cube

variable (x y : ∀ i, Cube (m i) (n i))
    (hm : Num Γ m) (hn : Num Γ n) (hw : Num Γ (fun i => (axes (m i) (n i)).size))
    (hx : Num Γ (fun i => ((axes (m i) (n i)).number (x i)).val))
    (hy : Num Γ (fun i => ((axes (m i) (n i)).number (y i)).val))
    (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val))

include hm hn hw hx hy hj

theorem unchanged :
    Num Γ (fun i => bit (∀ k, k ≠ j i → x i k = y i k)) := by
  have r := Num.finIndex Γ m
  have a := component (m := fun z => m z.1) (n := fun z => n z.1) (Γ := Γ.bindFin m)
    (fun z => x z.1) (hn.liftFin m) (hw.liftFin m)
    (hx.liftFin m) Sigma.snd r
  have b := component (m := fun z => m z.1) (n := fun z => n z.1) (Γ := Γ.bindFin m)
    (fun z => y z.1) (hn.liftFin m) (hw.liftFin m)
    (hy.liftFin m) Sigma.snd r
  have t := bit_and (bit_not (bit_eq_num r (hj.liftFin m)))
    (bit_not (a.same b (hn.liftFin m)))
  apply bit_forall (q := fun i k => k ≠ j i → x i k = y i k) hm
  apply (bit_not t).congr
  intro z
  apply congrArg bit
  simp only [not_and,not_not,Ne,Fin.ext_iff]

end Cube

end GI.RAM.Auxiliary.SingleExponential.Lifts
