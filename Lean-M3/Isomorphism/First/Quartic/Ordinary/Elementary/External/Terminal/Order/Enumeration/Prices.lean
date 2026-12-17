import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cell
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Parsed
import Isomorphism.Enumeration.Chief.Rows.Large
import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Scan.Scale

/-!
# Pricing one mixed cell on the reached row

The source bound pays for the local groups at the small positions.
The module dimension pays for the letter positions. Raising the
adaptive degree to cover the recursion depth changes the exponent
of the permutation scan by at most a factor of eight.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.Position.Batches.Mixed.Vector.Enumeration Mixed.EvaluationRAM

private theorem raised_bound (s : Scales) (hs : 5 ≤ s.d) :
    (raised s).d * (raised s).r ≤ s.d * s.r * 8 := by
  rw [raised_r]
  have a : (raised s).d ≤ 4 * s.d := by
    change 2 * s.d + 2 ≤ _
    omega
  have b : s.r + 1 ≤ 2 * s.r := by
    have := s.r_pos
    omega
  exact (Nat.mul_le_mul a b).trans_eq (by ring)

private theorem adaptive_power {d m : ℕ} (hd : 5 ≤ d) (hm : 0 < m) :
    2 ^ ((raised (adaptive d m)).d * (raised (adaptive d m)).r) ≤
      (GI.Enumeration.workScale d ^ scanFactor * m ^ 8) ^ 8 := by
  have h := raised_bound (adaptive d m) (hd.trans (adaptive_ge d m))
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (adaptive_scan hd hm (Nat.le_self_pow (by decide) m)) 8

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) (g : (z.atom r).group)

theorem rowWeight :
    2 ^ (z.evalCell r g).Y.omegaWeight ≤ z.M.dimension ^ 128 * z.C.sourceWeight := by
  let D := (z.atom r).display
  let : Group D.G := D.group
  let : Fintype D.X := D.points
  let : DecidableEq D.colors := D.decColors
  have h := (z.evalCell r g).node.omega_le D.charge.assign
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [pow_add]
  exact Nat.mul_le_mul D.letters D.charge.weight

theorem rowReserve {n : ℕ} (hn : z.C.sourceWeight ≤ n ^ wideSlotExponent) :
    (z.evalCell r g).Y.enumerationPrice z.rate ≤
      ((z.M.dimension ^ 128 * n ^ wideSlotExponent) *
        (GI.Enumeration.workScale d ^ scanFactor * z.M.dimension ^ 8) ^ 8) ^ factor := by
  have hm := z.M.dimension_pos_iff.mpr inferInstance
  unfold GI.Position.Batches.Mixed.Layout.enumerationPrice price
  rw [Nat.mul_comm factor,Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul
    ((z.rowWeight r g).trans (Nat.mul_le_mul_left _ hn)) (adaptive_power z.hd hm)) _

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] {r : ∀ i, (z i).Row}

theorem Parsed.prices (h : Parsed Γ z r) (g : ∀ i, ((z i).atom (r i)).group)
    (width : Num (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).size)
      (fun a => (((z a.1).evalCell (r a.1) (g a.1)).D.localList
        (((z a.1).evalCell (r a.1) (g a.1)).slot a.2)).length)) :
    EnumerationPrices Γ (fun i => (z i).evalCell (r i) (g i)) (fun i => (z i).rate) := by
  have hm := h.shown.data.dimension
  have scale := ChiefScan.Layers.adaptive_num h.shown.degree hm
  have depth := (Num.const Γ 100000).mul
    (Cap.fixed_power (Cap.log_num (scale.add (Num.const _ 2))) 2)
  refine ⟨fun i => (z i).admissible (r i) (g i),scale,depth,width,?_⟩
  obtain ⟨n,hn,hw⟩ := h.shown.weight
  have a := (Cap.fixed_power hm 128).mul (Cap.fixed_power hn wideSlotExponent)
  have b := (Cap.fixed_power h.shown.scale scanFactor).mul (Cap.fixed_power hm 8)
  exact ⟨_,Cap.fixed_power (a.mul (Cap.fixed_power b 8)) factor,
    fun i => (z i).rowReserve (r i) (g i) (hw i)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
