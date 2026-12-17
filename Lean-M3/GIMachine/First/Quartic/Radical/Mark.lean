import GIMachine.First.Quartic.Radical.Action
import GIMachine.First.Affine.Single.Number.Result
import GIReduce.Table.Quartic.Shape

/-!
# The marking of a single numbered column

The permutation for a point uses the inverse of the input element.
The degree of the cluster and its group need only the full numbering
of the first simple factor. All its points are active.
-/

namespace GI.RAM.First.Quartic.Chart

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic
open GI.RAM.First.Affine.Chart GI.RAM.First.Affine.Single

variable {α : Type} {Γ : Context α} (z : α → Job) (h : Affine.Chart.Input Γ z)
    (hP : Num Γ (fun i => GI.Quartic.requestScale (z i).d))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))

include h hP hg

theorem marked : Marked Γ (fun i => Canonical.marking (z i).step) g := by
  have hs := Seed.run z h
  have m := Affine.Chart.count Affine.Chart.orbit z hs
  have ho := order z hs hP
  let n := fun i => (z i).w.reps.length * (z i).w.order
  have hm := value (Γ := Γ.bindFin n) (fun j => z j.1) (hs.liftFin n)
    (fun j => (g j.1)⁻¹) ((hg.inv hs.data.size).liftFin n)
    (ho.liftFin n) Sigma.snd (Num.finIndex Γ n)
  refine ⟨m.mul ho,m,Number.parent_num z ho,?_,hm⟩
  exact (Num.const _ 1).congr (fun _ => (Image.bit_true (Finset.mem_univ _)).symm)

end GI.RAM.First.Quartic.Chart
