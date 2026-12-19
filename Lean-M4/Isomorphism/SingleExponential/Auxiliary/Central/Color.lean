import Isomorphism.SingleExponential.Auxiliary.Central.Places
import Isomorphism.SingleExponential.Auxiliary.Operators.Row
import Isomorphism.SingleExponential.Affine.Scalar

/-!
# Reading the common coloring tests

Order the pairs by copy first, then by cut and coset. One simultaneous
orbit test on a pair and a universal color computes a row entry.
The permutation tables for the two actions use the same generator list.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open Operators.PaintOrder

namespace Family

variable (q : Family) (i : q.I)

abbrev letters := GI.Faithful.Positions.numbers q.v.n
abbrev Color := Coloring.Domain (Fin q.v.n)
abbrev palette : Axes q.Color := ⟨(slots q.letters).length,number q.letters⟩
abbrev letterAxis := Axes.fin q.v.n
abbrev marks : Axes (Marks (Fin q.v.n)) := q.letterAxis.sum (q.palette.product q.palette)
abbrev tests := (Axes.fin 6).sum q.marks
abbrev expanded := (Axes.fin 4).sum q.tests

abbrev pairAction :=
  (q.pairs i).number.permCongrHom.toMonoidHom.comp (q.marking i).pairs.toPerm

theorem pair_apply (g : q.v.G) (z : (q.marking i).Z) :
    q.pairAction i g ((q.pairs i).number z) =
      (q.pairs i).number ((q.marking i).pairs.act z g⁻¹) := by
  change (q.pairs i).number.permCongr _ _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,RightAction.toPerm_apply]

theorem pair_row (z : (q.marking i).Z) (u v : q.Color) :
    Representation.Label.rowFrom (q.pairAction i) q.v.act
      ((q.pairs i).number ((q.marking i).basePair z)) ((q.pairs i).number z) u v ↔
      (q.marking i).flag (.inr (u,v)) z := by
  unfold Marking.flag Representation.Label.rowFrom
  dsimp only [Representation.Label.rowFrom]
  apply exists_congr
  intro g
  rw [q.pair_apply,Equiv.apply_eq_iff_eq,RightAction.toPerm_apply]

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem cardFin : Num Γ (fun a => Fintype.card (Fin (q a).v.n)) :=
  h.degree.congr fun _ => (Fintype.card_fin _).symm

theorem powFin : Num Γ (fun a => 2 ^ Fintype.card (Fin (q a).v.n)) :=
  h.budget.congr fun _ => by rw [Fintype.card_fin]

theorem ordered : PermList Γ (fun a => (q a).l.map
    ((PaintRAM.table (q a).letters).comp (q a).v.act)) :=
  Word.congr h.generators fun a => (Scalar.ordered (q a).l (q a).v.act).symm

theorem letterAxis : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).letterAxis) :=
  ⟨h.base,h.degree⟩

theorem palette : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).palette) :=
  ⟨h.base,PaintRAM.count (fun a => (q a).letters) h.cardFin h.powFin⟩

theorem marks : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).marks) :=
  h.letterAxis.sum (h.palette.product h.palette)

theorem constant (n : ℕ) : Axes.Visible Γ (fun a => (q a).K) (fun _ => Axes.fin n) :=
  ⟨h.base,Num.const _ n⟩

theorem tests : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).tests) :=
  (h.constant 6).sum h.marks

theorem expanded : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).expanded) :=
  (h.constant 4).sum h.tests

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem pairTable (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a))) :
    Scan.Table Γ (fun a => (q a).pairAction (i a) (g a)) := by
  let n := fun a => ((q a).pairs (i a)).size
  let x := fun z : Σ a, Fin (n a) => ((q z.1).pairs (i z.1)).atIndex z.2
  have px : Num (Γ.bindFin n) (fun z => (((q z.1).pairs (i z.1)).number (x z)).val) :=
    (Num.finIndex Γ n).congr fun z =>
      congrArg Fin.val (((q z.1).pairs (i z.1)).number.apply_symm_apply z.2).symm
  have v : Scan.Table Γ (fun a => (q a).v.act (g a)⁻¹) :=
    Word.congr (hg.inv h.degree) fun _ => by simp only [map_inv]
  apply Scan.table (h.pairs i hi).size
  apply ((h.liftFin n).pairMove (fun z => i z.1) (hi.liftFin n)
    (fun z => (g z.1)⁻¹) (v.liftFin n) x px).congr
  intro z
  have e := (q z.1).pair_apply (i z.1) (g z.1) (x z)
  rw [show ((q z.1).pairs (i z.1)).number (x z) = z.2 from
    Equiv.apply_symm_apply _ _] at e
  exact congrArg Fin.val e.symm

theorem pairList :
    PermList Γ (fun a => (q a).l.map ((q a).pairAction (i a))) := by
  let l := fun a => (q a).l
  let n := fun a => (l a).length
  let f := fun a => ⇑(q a).v.act
  apply Atom.Probe.mapTables (l := l) (fun a => (q a).pairAction (i a))
    (Atom.Probe.count (l := l) (f := f) h.generators)
  exact (h.liftFin n).pairTable _ (hi.liftFin n) (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := f) h.generators h.degree)

theorem row (z : ∀ a, ((q a).marking (i a)).Z)
    (hz : Num Γ (fun a => (((q a).pairs (i a)).number (z a)).val))
    (u v : ∀ a, (q a).Color) (hu : Num Γ (fun a => ((q a).palette.number (u a)).val))
    (hv : Num Γ (fun a => ((q a).palette.number (v a)).val)) :
    Num Γ (fun a => bit (((q a).marking (i a)).flag (.inr (u a,v a)) (z a))) := by
  apply (PaintRAM.row (fun a => (q a).letters) (fun a => (q a).v.act) (fun a => (q a).l)
    h.cardFin h.powFin h.ordered (fun a => (q a).top) (fun a => (q a).pairAction (i a))
    (h.pairs i hi).size (h.pairList i hi)
    (fun a => ((q a).pairs (i a)).number (((q a).marking (i a)).basePair (z a)))
    (fun a => ((q a).pairs (i a)).number (z a)) u v (h.basePair i hi z hz) hz hu hv).congr
  exact fun a => congrArg bit (propext ((q a).pair_row _ _ _ _))

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
