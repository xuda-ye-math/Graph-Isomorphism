import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Cell
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Request

/-!
# Paying for a fixed-label comparison

The factorial bound uses the original degree. The position count
is bounded through the tensor dimension. Neither step assumes a
composition bound on the permutation cover.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Primitive
open GI.Bound.CurrentTop GI.FiniteAlgebra.Transport
open Mixed.EvaluationRAM

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

theorem factorial : d.factorial ≤ 2 ^ (z.evalCell r).ℓ :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
    ((le_max_right _ _ : Nat.clog 2 d.factorial ≤ eta d).trans
      (Nat.le_mul_of_pos_left _ (by decide))))

theorem outer_gamma :
    let x := z.evalCell r
    Gamma x.d (x.Y.outer x.D.map.range.subtype).range := by
  let x := z.evalCell r
  have h : x.D.Respects := z.C.localBasisModel_respects z.main r
  exact (x.D.relativeBound h).gamma

theorem position_cap : 2 ^ (z.evalCell r).size ≤ z.M.dimension := by
  refine (z.C.localBasisModel z.main r).positions.trans ?_
  rw [z.M.dimension_eq]
  exact z.M.action.weight_le

private theorem ambientMap {G H : Type} [Group G] [Group H] (A : Subgroup G)
    (f : G →* H) (l : List A) (e : listGroup l = ⊤) :
    (asMembers _ l e).map (f.comp (A.subtype.comp (⊤ : Subgroup A).subtype)) =
      l.map (fun g => f g.val) := by
  rw [asMembers,List.map_map]
  exact List.attach_map_val (f := fun g : A => f g.val)

set_option maxHeartbeats 620000 in
private theorem labelGens :
    (z.evalCell r).D.gens =
      asMembers _ (z.C.rawGens r) (z.C.rawGens_top r) := rfl

theorem present :
    let x := z.evalCell r
    x.D.gens.map (z.u.comp ((x.C.labels.stabilizer x.i).subtype.comp
      (⊤ : Subgroup _).subtype)) = (z.C.rawGens r).map (fun g => z.u g.val) := by
  refine (congrArg (List.map (z.u.comp ((z.C.rawStabilizer r).subtype.comp
    (⊤ : Subgroup _).subtype))) (z.labelGens r)).trans ?_
  exact ambientMap (z.C.rawStabilizer r) z.u (z.C.rawGens r) (z.C.rawGens_top r)

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z) (r : ∀ i, Fin (z i).C.lineRows.length)

include w

theorem Shown.localPrices (s : Roster Γ (fun i => (z i).evalCell (r i))) :
    Mixed.Local.Prices Γ (fun i => ((z i).evalCell (r i)).size)
      (fun i => ((z i).evalCell (r i)).ℓ) :=
  Mixed.Local.prices (fun i => (z i).hd) w.scale w.data.dimension s.positions
    ((Num.const Γ 20282).mul (Mixed.Local.eta_num w.degree w.scale))
    (fun i => (z i).position_cap (r i)) 20282 (fun _ => le_rfl)

theorem Shown.prices (s : Roster Γ (fun i => (z i).evalCell (r i))) :
    Prices Γ (fun i => (z i).evalCell (r i)) :=
  ⟨w.localPrices r s,fun i => (z i).outer_gamma (r i),fun i => (z i).factorial (r i)⟩

theorem Shown.actualGens (hr : Num Γ (fun i => (r i).val)) :
    PermList Γ (fun i =>
      let x := (z i).evalCell (r i)
      x.D.gens.map ((z i).u.comp ((x.C.labels.stabilizer x.i).subtype.comp
        (⊤ : Subgroup _).subtype))) :=
  Word.congr (w.rawGens r hr) fun i =>
    congrArg (Codec.permutation (z i).m).list.put ((z i).present (r i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
