import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Kernel
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Raw
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Representative
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Cell
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Budget

/-!
# The exact local coset transversal

The available public scale bounds the image-size cap. Only kernel
membership on represented words is used in the search. The unknown
matrix coordinates used in the mathematical definition of the
quotient test never enter the machine.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Vector.Coordinates

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V]

include w

open GI.Quartic GI.Bound.CurrentTop GI.RAM.ShortRead

omit [∀ i, Nontrivial (z i).M.V] in
theorem Shown.activeCap : Num Γ (fun i => 2 ^ (20282 * eta (d i))) := by
  have hk := Mixed.Local.eta_num w.degree w.scale
  have hl := Principal.Grade.power (Num.const Γ 2) hk w.scale (fun _ => by decide)
    (fun i => (Nat.pow_le_pow_right (by decide : 0 < 2)
      (eta_le_square (z i).hd)).trans (request_le_work _))
  apply (Cap.fixed_power hl 20282).congr
  intro i
  rw [← pow_mul,Nat.mul_comm (eta (d i))]

variable (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a)

include ha

theorem Shown.activeRepresentatives : PermList Γ (fun i =>
    ((z i).C.activeRepresentatives (a i)).map (fun g => (z i).u g.val)) := by
  let K := fun i => (ProjectiveImage.image ((z i).C.activeMotion (a i))).ker
  have hb : ∀ i, (K i).index ≤ 2 ^ (20282 * eta (d i)) := by
    intro i
    unfold K
    rw [Subgroup.index_ker]
    exact (z i).C.relative_order (z i).M.powerBase.K (z i).main (a i)
  exact Solvable.Selection.tails_word K
    (fun i => (z i).u.comp (SlotOrbit.Fix (z i).C.activePerm (a i)).subtype)
    (fun i => (z i).C.activeGenerators (a i)) (fun i => (z i).C.activeTest (a i))
    (fun i => (z i).C.activeTest_spec (a i)) w.data.degree w.activeCap
    (w.layers.activeGens a ha) hb (w.layers.activeMatches a ha)

theorem Shown.activeRosterLength :
    Num Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster.length) := by
  apply (w.activeRepresentatives a ha).count.congr
  intro i
  erw [(z i).C.activeRoster,List.length_map,List.length_map]

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

