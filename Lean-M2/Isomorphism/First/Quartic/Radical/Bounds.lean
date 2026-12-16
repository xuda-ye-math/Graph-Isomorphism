import Isomorphism.First.Quartic.Radical.Call
import GIMachine.First.Quartic.Radical.Budget
import GIReduce.Table.Fixed.Represented.Table

/-!
# Bounds for the initial labelled scheme

The visible allowance becomes a common bound for the point domains,
the local image orders, both row volumes, and the sizes of all names.
The plan is the original one, including its chosen generator order.
-/

namespace GI.Quartic.Table.Transitive.Call

open GI.RAM GI.RAM.First.Quartic.Transitive GI.Tables

variable {r : Rates} (v : Call r)

def W := budget r.operation v.j.size v.j.w.p v.n v.k (allowance v.j)
abbrev scale := v.z.scale v.j.scope v.rate v.j.t v.side v.side v.m v.U

theorem side_length : v.side.rows.length = v.k := List.length_finRange

theorem scale_le_W : v.scale ≤ v.W := by
  have hg : v.j.scope.gens.length ≤ v.j.size :=
    (Fixed.Represented.gens_length v.j.x).trans
      ((Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (v.j.t.min_measure v.j.R))
        (by decide : 3 ≤ 14)).trans v.j.enlarged)
  have ha : v.z.actors.gens.length ≤ v.j.w.p ^ 2 :=
    Label.Orbit.stabilizer_length v.j.scope v.τ v.start
  have hc : v.z.common.gens.length ≤ v.j.w.p ^ 2 := v.j.scope.length
  unfold scale Label.Input.scale Label.Input.baseSize
  rw [v.side_length]
  exact scale_le (n := v.n) (k := v.k) r.operation v.m v.U hg ha hc

theorem expansion : Label.allowance v.m v.U ≤ v.W :=
  (v.z.expansion v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem clusters : 2 ^ v.m ≤ v.W := Label.allowance_clusters.trans v.expansion

theorem local_order : 2 ^ v.U ≤ v.W := Label.allowance_local.trans v.expansion

theorem points : v.n ≤ v.W :=
  (v.z.points_count v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem volume : v.side.rows.length * Label.allowance v.m v.U ≤ v.W :=
  (v.z.source_size v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem bounded : v.plan.BoundedBy v.j.d v.W :=
  bounded_mono v.built.bounded v.scale_le_W

theorem fits : v.plan.Fits v.n (Label.allowance v.m v.U) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using v.built.fits

theorem listed : Fixed.Quartic.ListedLayer v.P v.j.d :=
  Fixed.Quartic.Labels.listed v.j.hd v.j.z v.j.proj

theorem small_grid : Label.Small v.j.w.p v.c := v.small

end GI.Quartic.Table.Transitive.Call
