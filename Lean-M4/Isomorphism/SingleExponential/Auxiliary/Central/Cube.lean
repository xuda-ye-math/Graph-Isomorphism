import GIMachine.Auxiliary.SingleExponential.Central.Cube
import Isomorphism.SingleExponential.Auxiliary.Central.Axes
import GIMachine.First.Quartic.LabelScheme.Roster
import GIMachine.First.Quartic.Terminal.Digits

/-!
# Reading one tensor coordinate

Address bits are obtained by division by a power of two. Its unary
size is always bounded by the visible dimension of the whole tensor.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central First.Quartic.LabelScheme

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {m n : α → ℕ}

def Sample (Γ : Formula.Context α) (b : α → Bool) : Prop :=
  Num Γ (fun i => bit (b i = true))

namespace Sample

variable {b c : α → Bool}

theorem same (h : Sample Γ b) (g : Sample Γ c) :
    Num Γ (fun i => bit (b i = c i)) := by
  apply (bit_eq_num h g).congr
  intro i
  cases b i <;> cases c i <;> simp [bit]

theorem neg (h : Sample Γ b) : Sample Γ (fun i => !b i) := by
  apply (bit_not h).congr
  intro i
  simp

theorem switch (h : Sample Γ b) (P : α → Prop) [∀ i, Decidable (P i)]
    (hp : Num Γ (fun i => bit (P i))) :
    Sample Γ (fun i => if P i then !b i else b i) := by
  apply (hp.iteEq (Num.const _ 1) h.neg h).congr
  intro i
  by_cases e : P i <;> simp [e]

end Sample

def SubsetBits (Γ : Formula.Context α) (x : ∀ i, Clifford.Bits (Fin (n i))) : Prop :=
  Sample (Γ.bindFin n) (fun z => x z.1 z.2)

namespace SubsetBits

variable {x y : ∀ i, Clifford.Bits (Fin (n i))} (h : SubsetBits Γ x)
include h

theorem same (g : SubsetBits Γ y) (hn : Num Γ n) :
    Num Γ (fun i => bit (x i = y i)) := by
  apply (bit_forall (q := fun i j => x i j = y i j) hn (Sample.same h g)).congr
  exact fun _ => congrArg bit (propext funext_iff.symm)

theorem toggle (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    SubsetBits Γ (fun i => Clifford.toggle (j i) (x i)) := by
  apply Sample.switch h (fun z => z.2 = j z.1)
  exact (bit_eq_num (Num.finIndex _ _) (hj.liftFin n)).congr fun _ =>
    congrArg bit (propext Fin.ext_iff.symm)

theorem pull (f : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (f i)) :
    SubsetBits Δ (fun i => x (f i)) := by
  refine Num.pull (Δ := Δ.bindFin (fun i => n (f i))) h (fun i => ⟨f i.1,i.2⟩) (Option.map r) ?_
  rintro (_|k) i
  · rfl
  exact hr k i.1

end SubsetBits

structure Component (Γ : Formula.Context α) (s : ∀ i, Index (Fin (n i))) : Prop where
  subset : SubsetBits Γ (fun i => (s i).1)
  block : Sample Γ (fun i => (s i).2)

theorem Component.same {s t : ∀ i, Index (Fin (n i))} (h : Component Γ s)
    (g : Component Γ t) (hn : Num Γ n) :
    Num Γ (fun i => bit (s i = t i)) :=
  (bit_and (h.subset.same g.subset hn) (h.block.same g.block)).congr fun _ =>
    congrArg bit (propext Prod.ext_iff.symm)

namespace Cube

variable (x : ∀ i, Cube (m i) (n i)) (hn : Num Γ n)
    (hw : Num Γ (fun i => (axes (m i) (n i)).size))
    (hx : Num Γ (fun i => ((axes (m i) (n i)).number (x i)).val))
    (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val))

include hn hw hx hj

theorem digit (k : ∀ i, Fin (n i + 1)) (hk : Num Γ (fun i => (k i).val)) :
    Sample Γ (fun i => Fin.cons (α := fun _ => Bool)
      (x i (j i)).2 (x i (j i)).1 (k i)) := by
  let q := fun i => finProdFinEquiv (j i,k i)
  have hq : Num Γ (fun i => (q i).val) := hk.add ((hn.add (Num.const _ 1)).mul hj)
  have hp := First.Quartic.Terminal.twoPow hq hw fun i =>
    Nat.pow_le_pow_right (by decide) (q i).isLt.le
  apply (bit_eq_num (Coeff.residue (Atom.Prime.divide hx hp) (Num.const _ 2))
    (Num.const _ 1)).congr
  intro i
  simp only [q,← read (x i) (j i) (k i),Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem component : Component Γ (fun i => x i (j i)) := by
  constructor
  · have h := digit (m := fun z => m z.1) (n := fun z => n z.1) (Γ := Γ.bindFin n)
      (fun z => x z.1) (hn.liftFin n) (hw.liftFin n) (hx.liftFin n)
      (fun z => j z.1) (hj.liftFin n) (fun z => z.2.succ)
      ((Num.finIndex Γ n).add (Num.const _ 1))
    simpa only [SubsetBits,Fin.cons_succ] using h
  simpa only [Fin.cons_zero] using digit x hn hw hx j hj (fun _ => 0) (Num.const _ 0)

end Cube

end GI.RAM.Auxiliary.SingleExponential.Lifts
