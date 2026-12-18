import Isomorphism.First.Quartic.LowerOps.Prefix
import Isomorphism.Quartic.Graph.Lower.Single

/-!
# One successful alignment in the lower sweep

The transporter is computed on every parent pair, including failures.
On a successful pair, a transversal cursor determines the exact input
of the conjunction block and the translation applied on return.
-/

namespace GI.Quartic.Table.Lower.TrialWords

open GI.Tables GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Quartic.LowerOps (Data)

private theorem selectedTarget {α : Type} {Γ : Context α}
    {z : α → First.Affine.Transversal.Job} (d : Data Γ z)
    (t : ∀ i, GeneratorCoset (z i).H) (k : ∀ i, (z i).L.Index)
    (hs : First.Scan.Table Γ (fun i => (z i).v (t i).rep))
    (hk : Num Γ (fun i => (k i).val)) :
    First.Scan.Table Γ (fun i => (z i).v (Fixed.OrbitLayer.target (z i).L (t i).rep (k i))) :=
  d.target (u := fun i => (t i).rep) (j := k) hs hk

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    (x : α → Round r) (src : Word Γ (fun i => (x i).input H))

include src

theorem parsed :
    Parsed Γ H (fun i => (x i).j) (fun i => (x i).B)
      (fun i => visible (x i).U :: (x i).xs) (fun i => (x i).ρ) (fun i => (x i).c) :=
  parse src

theorem data : Data Γ (fun i => (x i).z) :=
  (parsed x src).data (fun i => (x i).chief) (fun i => (x i).small)

variable {a b : ∀ i, (x i).Parent}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include ha hb

theorem align : Word Γ (fun i => (x i).j.answer ((x i).align (a i) (b i))) :=
  (data x src).align (a := a) (b := b) ha hb

variable {t : ∀ i, GeneratorCoset (x i).j.x.acting}
    (ht : ∀ i, (x i).align (a i) (b i) = some (t i))
    {k : ∀ i, (x i).Index} (hk : Num Γ (fun i => (k i).val))

include ht in
theorem selected :
    First.Scan.Table Γ (fun i => (x i).z.v (t i).rep) :=
  (data x src).alignRep (a := a) (b := b) (t := t) ha hb ht

include ht hk

theorem target :
    First.Scan.Table Γ (fun i => (x i).z.v (Fixed.OrbitLayer.target (x i).z.L (t i).rep (k i))) :=
  selectedTarget (data x src) t k
    (selected x src (a := a) (b := b) (t := t) ha hb ht) hk

theorem trial : Word Γ (fun i => ImposeBlock.input (x i).j
    ((x i).terms (a i) (t i).rep (k i))) :=
  (data x src).imposeInput (a := a) (u := fun i => (x i).target (t i).rep (k i)) ha
    (target x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk)

theorem shift (hz : Word Γ (fun i => (x i).j.answer
    (((x i).child (a i) (t i).rep (k i)).run (x i).j.g))) :
    Word Γ (fun i => (x i).j.answer (((x i).trial (a i) (t i).rep (k i)).run (x i).j.g)) := by
  apply ((data x src).shift (u := fun i => (x i).target (t i).rep (k i))
    (c := fun i => ((x i).child (a i) (t i).rep (k i)).run (x i).j.g)
    (target x src (a := a) (b := b) (t := t) (k := k) ha hb ht hk) hz).congr
  intro i
  exact congrArg (x i).j.answer ((x i).trial_run _ _ _).symm

end GI.Quartic.Table.Lower.TrialWords
