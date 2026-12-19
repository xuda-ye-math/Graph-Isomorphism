import GIMachine.Auxiliary.SingleExponential.Central.Transport

/-!
# Ordered generators of the next layer

Project each generator and keep its original permutation domain. A
sift of these projected generators gives the next generating list,
uniformly bounded by the square of the original degree.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Service GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential
open GI.Tables.Fixed GI.MinimalNormal

open GI.Auxiliary.SingleExponential.Central

namespace Seed

variable (u : Seed)

def adjust (g : u.v.G) (i : u.Index) :=
  correction u.layer.distinct (u.permutation g i)

def corrections (g : u.v.G) :=
  (List.finRange u.reps.length).map (fun i => u.layer.embed i (u.adjust g i))

theorem projection (g : u.v.G) : (u.layer.project g).val = g * (u.corrections g).prod := by
  rw [u.layer.corrected g (u.permutation g) (u.change_eq g)]
  exact congrArg (g * ·) (u.layer.pack (u.adjust g) (List.finRange _)
    (List.nodup_finRange _) List.mem_finRange).symm

abbrev next := u.v.restrict u.layer.K

abbrev projected := u.s.map u.layer.project

abbrev short := u.next.D.reduce u.projected

theorem short_top : listGroup u.short = ⊤ := by
  refine (u.next.D.reduce_eq u.projected).trans ?_
  change listGroup (u.s.map u.layer.project) = (⊤ : Subgroup u.layer.K)
  rw [listGroup_map,u.top]
  exact Subgroup.map_top_of_surjective _ u.layer.project_onto

theorem short_bound : u.short.length ≤ u.v.n ^ 2 := by
  have h := u.next.D.reduce_bound u.projected
  rw [u.next.size] at h
  exact h

theorem next_series : Forest.Series u.layer.K := u.layer.series u.series

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
