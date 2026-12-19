import GIMachine.Auxiliary.SingleExponential.Central.Local

/-!
# The displayed generators of a split layer

The local list has one entry per factor and moving letter. Appending
the short generators of the complement spans the whole current group.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Node.Branch

variable (b : Branch)

abbrev count := b.u.reps.length * (b.u.n - 2)

def atIndex (i : Fin b.count) : b.p.v.G :=
  b.L.generator i.divNat (b.point i.modNat)

def localList := (List.finRange b.count).map b.atIndex

abbrev ks : List b.L.K := b.u.short

theorem ks_top : listGroup b.ks = ⊤ := b.u.short_top

def display := b.localList ++ b.ks.map b.L.K.subtype

private theorem position {m n : ℕ} {A : Type} (f : Fin m → Fin n → A) (j : Fin m) (r : Fin n) :
    f j r ∈ (List.finRange (m * n)).map (fun z => f z.divNat z.modNat) := by
  refine List.mem_map.mpr ⟨finProdFinEquiv (j,r),List.mem_finRange _,?_⟩
  exact congrArg (fun z : Fin m × Fin n => f z.1 z.2) (finProdFinEquiv.symm_apply_apply (j,r))

theorem local_mem (j : b.u.Index) (t : b.L.Points) : b.L.generator j t ∈ b.localList := by
  obtain ⟨r,hr⟩ := b.points t
  rw [← hr]
  exact position (fun i k => b.L.generator i (b.point k)) j r

theorem embedded (j : b.u.Index) (t : b.L.T) : b.L.embed j t ∈ listGroup b.localList := by
  have h : Subgroup.closure (Set.range (cycle b.L.distinct)) ≤
      (listGroup b.localList).comap (b.L.embed j) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r,rfl⟩
    exact Subgroup.subset_closure (k := {x | x ∈ b.localList}) (b.local_mem j r)
  rw [Central.generated] at h
  exact h (Subgroup.mem_top t)

theorem power_mem (n : b.L.N) : n.val ∈ listGroup b.localList := by
  have he := b.L.pack (b.L.e n) (List.finRange b.u.reps.length)
    (List.nodup_finRange _) List.mem_finRange
  rw [MulEquiv.symm_apply_apply] at he
  rw [← he]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact b.embedded j _

theorem generated : listGroup b.display = ⊤ := by
  rw [display,listGroup_append,listGroup_map,b.ks_top,Subgroup.map_top,Subgroup.subtype_range]
  apply top_unique
  intro x _
  obtain ⟨⟨n,k⟩,rfl⟩ := b.L.complement.surjective x
  exact Subgroup.mul_mem _ (le_sup_left (a := listGroup b.localList)
    (b := b.L.K) (b.power_mem n)) (le_sup_right (a := listGroup b.localList)
      (b := b.L.K) k.property)

end Node.Branch

end GI.RAM.Auxiliary.SingleExponential.Lifts
