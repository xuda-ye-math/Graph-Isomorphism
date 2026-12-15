import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Restriction

/-!
# Executing the boundary above the solvable subgroup

Each orbit is passed to the ordinary listed interpreter after the
ordered restriction of its grid. The last conjunction retains all
requests, including the ones from repeated orbits.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Seen

variable {α : Type} {Γ : Context α} {b : α → Board} (h : Seen Γ b)
    (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)

include h

theorem access (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    Labelled.Interpreter.Access Γ (fun i => (b i).problem (hk i) (j i)) := by
  have k := h.toReady
  refine ⟨⟨k.degree,k.home.size,k.n,k.unit.m,h.n,hj,Num.const _ 0,
    Num.const _ 0,k.cap,k.parent,?_,k.points,h.columns,?_⟩,k.home.ambient⟩
  · exact First.Direct.Mask.bits (p := fun _ j => j ∈ Finset.univ) k.n
      ((Num.const _ 1).congr fun j => (bit_true (Finset.mem_univ j.2)).symm)
  · intro β Δ e inc a c ha hc
    exact (h.weaken inc).cell a c ha hc

theorem solve (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val))
    (live : Permit Γ (fun i => (b i).z.place) (fun i => (b i).solve (hk i) (j i))) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).solve (hk i) (j i)) := by
  have eq := funext (fun i => (b i).worker (hk i) (j i))
  rw [eq] at live ⊢
  exact Labelled.Clusters.solver _ (h.access hk j hj) live

theorem one (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val))
    (live : Permit Γ (fun i => (b i).z.place) (fun i => (b i).one (hk i) (j i))) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).one (hk i) (j i)) := by
  have eq := funext (fun i => (b i).descend (hk i) (j i))
  rw [eq] at live ⊢
  exact (h.slice j hj).solve
    (fun i => (hk i).trans (Label.Orbit.kernel_roster (b i).τ ((b i).roster (j i))))
    (fun i => Label.Orbit.first (b i).z.S (b i).τ (j i)) (Num.const _ 0) live

theorem upper
    (live : Permit Γ (fun i => (b i).z.place)
      (fun i => (b i).z.upper (b i).τ (hk i) (b i).c)) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).z.upper (b i).τ (hk i) (b i).c) := by
  refine Primitive.Abelian.together h.home h.n (fun i => (b i).one (hk i)) live ?_
  intro β Δ e inc j hj port
  exact (h.weaken inc).one (fun i => hk (e i)) j hj port

end Seen


end GI.Quartic.TableRAM.Lifted.Cover
