import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Layout

/-!
# Coordinates of an actual label-stabilizer generator

The local multiplier at an output slot uses the transition at the
inverse outer image. The loop lives in the stabilizer of the orbit
representative, so its projection is exactly a listed local value.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

open GI.FiniteAlgebra.Transport

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

abbrev Raw := z.C.rawStabilizer r
abbrev Member := (⊤ : Subgroup ((z.evalCell r).C.labels.stabilizer (z.evalCell r).i))

abbrev forget (g : Member z r) : Raw z r := g.val

private theorem projection {G : Type} [Group G] (s : List G) (h : listGroup s = ⊤) :
    (asMembers ⊤ s h).map Subtype.val = s := by
  rw [asMembers,List.map_map]
  exact (List.attach_map_val (l := s) (f := id)).trans (List.map_id _)

set_option maxHeartbeats 900000 in
theorem declared :
    (z.evalCell r).D.gens = asMembers ⊤ (z.C.rawGens r) (z.C.rawGens_top r) := rfl

theorem originals :
    (z.evalCell r).D.gens.map (forget z r) = z.C.rawGens r :=
  (congrArg (List.map (forget z r)) (declared z r)).trans
    (projection (z.C.rawGens r) (z.C.rawGens_top r))

theorem outer (g : Member z r) (a : z.C.activeSlots) :
    ((z.evalCell r).D.map g).val.outer (rows z r a) =
      rows z r (z.C.activePerm (forget z r g).val a) := rfl

abbrev prior (g : Raw z r) (a : z.C.activeSlots) :=
  (z.C.activePerm g.val)⁻¹ a

theorem priorColor (g : Raw z r) (a : z.C.activeSlots) :
    (z.evalCell r).Y.color (rows z r (prior z r g a)) = (z.evalCell r).Y.color (rows z r a) := by
  apply (sameColor _ _ _ _).mpr
  have hh := (z.C.rawOrbit r).stable g⁻¹ a
  rw [map_inv] at hh
  exact hh

def loop (g : Raw z r) (a : z.C.activeSlots) : SlotOrbit.Fix z.C.activePerm (anchor z r a) :=
  SlotOrbit.up z.C.activePerm (z.C.rawStabilizer r) (anchor z r a)
    ((z.C.rawOrbit r).transitions.step (kind z r a) g a rfl)

theorem loop_eq (g : Raw z r) (a : z.C.activeSlots) :
    (loop z r g a).val =
      ((z.C.rawOrbit r).transport (z.C.activePerm g.val a)).val * g.val *
        ((z.C.rawOrbit r).transport a).val⁻¹ := rfl

abbrev term (g : Raw z r) (a : z.C.activeSlots) :=
  insert z r (kind z r a) ((factor z r (kind z r a)).read (loop z r g a))

theorem base (g : Member z r) (a : z.C.activeSlots) :
    ((z.evalCell r).D.map g).val.base (rows z r a) =
      term z r (forget z r g) (prior z r (forget z r g) a) := rfl

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
