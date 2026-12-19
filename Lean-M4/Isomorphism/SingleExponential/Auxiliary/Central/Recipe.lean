import Isomorphism.SingleExponential.Auxiliary.Central.Apply
import GITheory.Auxiliary.SingleExponential.Central.FamilyWidth

/-!
# A physical exact rule for any prescribed family

The same ordered rule handles singular and invertible maps. Its
argument action, the inclusion, and both sets of columns are given
on arbitrary visible inputs. The number of extra argument bits is
the binary length of the original number of labels.
-/

set_option autoImplicit false

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open MulOpposite

namespace Family

variable (q : Family)

theorem exactRule : Encoding.Exact q.action q.operator q.injection q.P.Allowed :=
  q.partition.encoding (π := q.v.act) q.charts q.tag q.tagged

theorem unital : q.recipe.Unital :=
  q.partition.unital (π := q.v.act) q.charts q.tag

theorem domainWidth : q.domain.m ≤ 2 ^ (16006 * q.v.n) + q.v.n + 10 + q.width := by
  change q.arguments.size ≤ _
  rw [q.arguments.size_eq]
  simpa only [Fintype.card_fin] using Prescription.Partition.width (Fin q.v.n) q.width

theorem nativeWidth : q.result.m ≤ q.original.m * 2 ^ (1483 * q.v.n + 2) := by
  have h : finrank q.K.F q.result.V ≤ finrank q.K.F q.original.V *
      2 ^ (1483 * Fintype.card (Fin q.v.n) + 2) :=
    q.partition.dimension (π := q.v.act) q.charts
  rwa [finrank_eq_card_basis q.result.basis,finrank_eq_card_basis q.original.basis,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h

theorem primeWidth : q.result.n ≤ q.original.n * 2 ^ (1483 * q.v.n + 2) :=
  (Nat.mul_le_mul_right q.K.k q.nativeWidth).trans_eq (Nat.mul_right_comm _ _ _)

abbrev first : q.Arg := .inr (.inl 0)

open scoped Classical in
def unit : q.domain.V := Pi.single q.first 1

theorem unit_left : q.recipe.left q.unit = 1 := by
  classical
  change Encoding.column q.operator (Pi.single q.first 1) = _
  rw [Encoding.single]
  have h : q.operator q.first = 1 :=
    q.partition.first (π := q.v.act) q.charts q.tag
  rw [h]
  rfl

theorem unit_right : q.recipe.right q.unit = 1 := q.unit_left

theorem unit_fixed (g : q.v.G) : q.recipe.action.act g q.unit = q.unit := by
  classical
  exact Encoding.permutation_single q.action g q.first

private theorem applyPartition {F G I Q X : Type} [Field F] [Group G] [Fintype X] [DecidableEq X]
    [Fintype Q] [DecidableEq Q] {P : Prescription F G I} {π : G →* Equiv.Perm X}
    (R : P.Partition Q) (C : ∀ q, (R.sub q).Chart π) {r : ℕ} (tag : Q → Fin r → Bool)
    [Fintype (Prescription.Partition.Tests X r)]
    (d : Prescription.Partition.Tests X r → F) (v : R.U C) :
    ((R.recipe C tag).left d).unop v = ∑ l, d l • R.op C tag l v := by
  change unop (∑ l, d l • MulOpposite.op (R.op C tag l)) v = _
  rw [Finset.unop_sum,LinearMap.sum_apply]
  rfl

theorem evaluate (d : q.domain.V) (v : q.result.V) :
    (q.recipe.left d).unop v = ∑ l, d l • q.operator l v := by
  have h := applyPartition q.partition q.charts q.tag d v
  convert h

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem unit : Word Γ (fun a => (q a).domain.vector (q a).unit) := by
  classical
  have x : Num Γ (fun a => ((q a).arguments.number (q a).first).val) := by
    apply (h.width.add (Num.const _ 0)).congr
    intro a
    rw [Family.arguments,Family.first,Axes.right,Family.expanded,Axes.left]
    rfl
  apply (h.domain.axis (fun a => (q a).arguments.number (q a).first) x).congr
  exact fun a => congrArg (q a).domain.vector ((q a).arguments.axis _ _)

theorem evaluate (d : ∀ a, (q a).domain.V) (hd : Word Γ (fun a => (q a).domain.vector (d a)))
    (v : ∀ a, (q a).result.V) (hv : Word Γ (fun a => (q a).result.vector (v a))) :
    Word Γ (fun a => (q a).result.vector (((q a).recipe.left (d a)).unop (v a))) := by
  let y := fun a l => d a l • (q a).operator l (v a)
  have u : Word Γ (fun a => (q a).result.vector (∑ l, y a l)) := by
    apply h.result.sumOver h.arguments y
    intro β Δ e r x hx
    have t := h.pull e r.port r.value
    have c := t.arguments.value (fun z => d (e z)) (hd.pull e r.port r.value) x hx
    have w := t.operator (fun z => v (e z)) (hv.pull e r.port r.value) x hx
    exact t.result.scale _ w _ c
  exact u.congr fun a => congrArg (q a).result.vector ((q a).evaluate _ _).symm

theorem ruleColumns (d : ∀ a, (q a).domain.V)
    (hd : Word Γ (fun a => (q a).domain.vector (d a))) :
    Word Γ (fun a => (q a).result.matrix ((q a).recipe.left (d a)).unop) := by
  have t : Word (Γ.bindFin fun a => (q a).result.n)
      (fun z => (q z.1).result.vector (((q z.1).recipe.left (d z.1)).unop ((q z.1).result.b z.2))) :=
    (h.liftFin fun a => (q a).result.n).evaluate (fun z => d z.1) (hd.liftFin _)
      (fun z => (q z.1).result.b z.2) h.result.all
  exact h.result.pack (b := fun a => (q a).result) (fun a => ((q a).recipe.left (d a)).unop) t

theorem ruleAction (g : ∀ a, (q a).v.G)
    (hg : Scan.Table Γ (fun a => (q a).v.act (g a))) :
    Word Γ (fun a => (q a).domain.matrix ((q a).recipe.action.act (g a))) := by
  let n := fun a => (q a).domain.n
  apply h.domain.pack (b := fun a => (q a).domain) (fun a => (q a).recipe.action.act (g a))
  exact (h.liftFin n).action (fun z => g z.1) (hg.liftFin n)
    (fun z => (q z.1).domain.b z.2) h.domain.all

theorem inclusion :
    Word Γ (fun a => (q a).original.table (q a).result (q a).injection) := by
  let n := fun a => (q a).original.n
  apply h.original.pack (b := fun a => (q a).result) (fun a => (q a).injection)
  exact (h.liftFin n).injection (fun z => (q z.1).original.b z.2) h.original.all

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
