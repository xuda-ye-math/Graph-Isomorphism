import GIMachine.Auxiliary.SingleExponential.Central.Parts
import Isomorphism.SingleExponential.Auxiliary.Central.Axes
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
import GIMachine.Quartic.Affine.Principal.Bits

/-!
# Enumerating the ordered summand coordinates

A record gives the summand number and its local native coordinate.
Their concatenation supports both lookup by global index and the
reverse lookup of a supplied pair of numbers.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open First.Quartic.Inflation.Affine.Mixed
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {K : α → Ground}

namespace Native.Parts

structure Visible (Γ : Formula.Context α) {K : α → Ground} (p : ∀ i, Parts (K i)) : Prop where
  order : Axes.Visible Γ K (fun i => (p i).order)
  parts : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ z, (p (e z)).I, Num Δ (fun z => (p (e z)).rank (x z)) →
      Native.Visible Δ (fun z => (p (e z)).term (x z))

namespace Visible

variable {p : ∀ i, Parts (K i)} (h : Visible Γ p)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => p (e i)) :=
  ⟨h.order.pull e r he,fun {_} {_} {f} t => h.parts (e := e ∘ f)
    ⟨t.port ∘ r,fun k i => (t.value (r k) i).trans (he k _)⟩⟩

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => p z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem term (x : ∀ i, (p i).I) (hx : Num Γ (fun i => (p i).rank (x i))) :
    Native.Visible Γ (fun i => (p i).term (x i)) :=
  h.parts (e := id) ⟨id,fun _ _ => rfl⟩ x hx

theorem indices : Archive.Visible Γ (fun i => (p i).code) (fun i => (p i).indices) := by
  let l := fun i => List.finRange (p i).order.size
  let n := fun i => (l i).length
  let u := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let x := fun z => (p z.1).order.atIndex (u z)
  have t : Num (Γ.bindFin n) (fun z => (p z.1).rank (x z)) := by
    apply (Num.finIndex Γ n).congr
    intro z
    simp [rank,x,u,l,Axes.atIndex]
  have d := ((h.liftFin n).term x t).native
  let m := fun z => List.finRange ((p z.1).dim (u z))
  let k := fun z => (m z).length
  apply Archive.flatMap (f := fun i => (p i).code) l (fun i => (p i).block)
    (h.order.size.congr fun _ => List.length_finRange.symm)
  apply Archive.map (f := fun z => (p z.1).code) m
    (fun z => Sigma.mk (β := fun i => Fin ((p z.1).term i).m) (x z))
    (d.congr fun _ => List.length_finRange.symm)
  have v : Num ((Γ.bindFin n).bindFin k) (fun z => ((m z.1).get z.2).val) :=
    (Num.finIndex _ k).congr fun _ => by simp [m]
  exact (t.liftFin k).put.append v.put

theorem combined : Native.Visible Γ (fun i => (p i).combined) :=
  ⟨h.order.field,h.indices.count⟩

theorem read (j : ∀ i, Fin (p i).combined.m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (p i).rank ((p i).indices.get (j i)).1) ∧
    Num Γ (fun i => ((p i).indices.get (j i)).2.val) := by
  have v := h.indices.get j hj
  refine ⟨v.headField.congr fun _ => field_zero _ _,?_⟩
  apply (v.field (Num.const _ 1)).congr
  intro i
  rw [code,field_succ]
  exact (by simpa only [List.append_nil] using
    field_zero ((p i).indices.get (j i)).2.val [])

theorem find (z : ∀ i, (p i).Index)
    (hx : Num Γ (fun i => (p i).rank (z i).1)) (hy : Num Γ (fun i => (z i).2.val)) :
    Num Γ (fun i => ((p i).number (z i)).val) := by
  let n := fun i => (p i).combined.m
  have t : Word Γ (fun i => (p i).code (z i)) := hx.put.append hy.put
  apply locate h.combined.native
  apply (First.Quartic.Inflation.Affine.Principal.equal_num h.indices.entries (t.liftFin n)).congr
  intro y
  apply congrArg bit
  apply propext
  rw [(p y.1).code_injective.eq_iff]
  exact (p y.1).number.symm_apply_eq

theorem get (v : ∀ i, (p i).V)
    (hv : Word Γ (fun i => (p i).combined.vector (v i)))
    (x : ∀ i, (p i).I) (hx : Num Γ (fun i => (p i).rank (x i))) :
    Word Γ (fun i => ((p i).term (x i)).vector (v i (x i))) := by
  let n := fun i => ((p i).term (x i)).m
  let j := fun z : Σ i, Fin (n i) => (⟨x z.1,z.2⟩ : (p z.1).Index)
  apply (h.term x hx).assemble
  have r := h.liftFin n
  have u := r.find j (hx.liftFin n) (Num.finIndex Γ n)
  apply (r.combined.coordinate (fun z => v z.1) (hv.liftFin n)
    (fun z => (p z.1).number (j z)) u).congr
  exact fun z => congrArg (K z.1).scalar ((p z.1).component_at _ _ _)

theorem pack (v : ∀ i, (p i).V)
    (hv : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x : ∀ z, (p (e z)).I, Num Δ (fun z => (p (e z)).rank (x z)) →
      Word Δ (fun z => ((p (e z)).term (x z)).vector (v (e z) (x z)))) :
    Word Γ (fun i => (p i).combined.vector (v i)) := by
  let n := fun i => (p i).combined.m
  let j := fun z : Σ i, Fin (n i) => (p z.1).indices.get z.2
  let r := h.liftFin n
  obtain ⟨a,b⟩ := r.read Sigma.snd (Num.finIndex Γ n)
  have t := hv (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩ (fun z => (j z).1) a
  apply h.combined.assemble
  apply ((r.term (fun z => (j z).1) a).coordinate _ t (fun z => (j z).2) b).congr
  exact fun z => congrArg (K z.1).scalar ((p z.1).component _ z.2).symm


end Visible
end Native.Parts
end GI.RAM.Auxiliary.SingleExponential.Lifts
