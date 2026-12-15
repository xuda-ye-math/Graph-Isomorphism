import GIReduce.Bound.Ordinary.Nonprincipal.Positions

/-!
# Equal dimensions of the simple positions

The original action carries each summand isomorphically to every
other summand. This gives an exact multiplicity formula in the
original dimension, before the kernel orbits are grouped together.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

noncomputable def positionDimension := finrank (ZMod p) (w.system.piece (w.label 1))

theorem positionDimension_eq (i : w.Index) :
    finrank (ZMod p) (w.system.piece i) = w.positionDimension := by
  obtain ⟨g,hg⟩ := w.system.transitive (w.label 1) i
  rw [← hg,← w.system.moves_piece]
  exact (LinearEquiv.ofBijective _ (N.action.bijective g)).finrank_map_eq _

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem positionDimension_pos : 0 < w.positionDimension := by
  rw [positionDimension,Module.finrank_pos_iff]
  exact Submodule.nontrivial_iff_ne_bot.mpr (w.system.nonzero hs x.cocycle (noFixed hs w.active) hn _)

theorem positionDimension_mul : w.points.length * w.positionDimension = N.dimension := by
  have h := w.system.internal hs x.cocycle (noFixed hs w.active) hn
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap w.system.piece) h
  rw [N.dimension_eq,← e.finrank_eq,Module.finrank_directSum]
  simp_rw [w.positionDimension_eq]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr w.index,Fintype.card_fin,smul_eq_mul]

theorem orbitPositionDimension_mul :
    (w.orbitLayer s).count * w.positionCount s O * w.positionDimension = N.dimension := by
  rw [w.orbit_position_count,w.positionDimension_mul hs hn]

end GI.Vector.Affine.Job.Seed
