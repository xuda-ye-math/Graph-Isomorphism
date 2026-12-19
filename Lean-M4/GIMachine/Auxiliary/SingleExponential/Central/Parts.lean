import GIMachine.Auxiliary.SingleExponential.Central.Axes
import Mathlib.LinearAlgebra.StdBasis

/-!
# Ordered bases for varying summands

List the summands in their given order. Within a summand, list each
native basis vector in increasing order. A null summand contributes
no coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Native

structure Parts (K : Ground) where
  I : Type
  [finite : Fintype I]
  order : Axes I
  term : I → Native K

namespace Parts

attribute [instance] finite

variable {K : Ground} (p : Parts K)

abbrev Index := Σ i, Fin (p.term i).m
abbrev V := ∀ i, (p.term i).V
abbrev rank (i : p.I) := (p.order.number i).val
abbrev dim (u : Fin p.order.size) := (p.term (p.order.atIndex u)).m

def block (u : Fin p.order.size) : List p.Index :=
  (List.finRange (p.dim u)).map (Sigma.mk (p.order.atIndex u))

def indices := (List.finRange p.order.size).flatMap p.block

theorem first {u : Fin p.order.size} {z : p.Index} (hz : z ∈ p.block u) :
    z.1 = p.order.atIndex u := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  rfl

theorem nodup : p.indices.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_,(List.nodup_finRange _).imp ?_⟩
  · exact List.Nodup.map (fun _ _ e => Sigma.mk.inj_iff.mp e |>.2 |>.eq)
      (List.nodup_finRange _)
  intro u v ne z hu hv
  exact ne (p.order.number.symm.injective ((p.first hu).symm.trans (p.first hv)))

theorem mem (z : p.Index) : z ∈ p.indices := by
  rcases z with ⟨i,j⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.order.number i,List.mem_finRange _,?_⟩
  let f := fun u : p.I => (List.finRange (p.term u).m).map (Sigma.mk (β := fun a => Fin (p.term a).m) u)
  change Sigma.mk i j ∈ f (p.order.number.symm (p.order.number i))
  rw [Equiv.symm_apply_apply]
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

def number : p.Index ≃ Fin p.indices.length :=
  (Equiv.ofBijective p.indices.get
    ⟨List.nodup_iff_injective_get.mp p.nodup,fun z => List.get_of_mem (p.mem z)⟩).symm

abbrev combined : Native K where
  V := p.V
  m := p.indices.length
  basis := (Pi.basis fun i => (p.term i).basis).reindex p.number

theorem component (v : p.V) (j : Fin p.combined.m) :
    p.combined.basis.repr v j =
      (p.term (p.indices.get j).1).basis.repr (v (p.indices.get j).1) (p.indices.get j).2 := by
  exact Basis.repr_reindex_apply _ _ _ _

theorem component_at (v : p.V) (i : p.I) (j : Fin (p.term i).m) :
    p.combined.basis.repr v (p.number ⟨i,j⟩) = (p.term i).basis.repr (v i) j := by
  simp only [combined,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Pi.basis_repr]

def code (z : p.Index) := Codec.nat.put (p.rank z.1) ++ Codec.nat.put z.2.val

theorem code_injective : Function.Injective p.code := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ e
  have h : p.rank i = p.rank i' :=
    (field_zero _ _).symm.trans ((congrArg (fun w => field w 0) e).trans (field_zero _ _))
  cases p.order.number.injective (Fin.ext h)
  have t : Codec.nat.put j.val = Codec.nat.put j'.val := List.append_cancel_left e
  have he := Codec.nat.injective t
  exact congrArg (Sigma.mk i) (Fin.ext he)

end Parts
end Native
end GI.RAM.Auxiliary.SingleExponential.Lifts
