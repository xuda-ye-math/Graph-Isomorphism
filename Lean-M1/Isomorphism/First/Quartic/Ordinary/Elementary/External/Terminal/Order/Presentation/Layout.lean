import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Cell
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Raw
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Run

/-!
# The position and local lists of the installed evaluation model

There are no letter positions. The formal positions are exactly the
active rows, and the local product map preserves their list order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

open GI.Vector.Coordinates.SlotOrbit

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

def rows : z.C.activeSlots ≃ (z.evalCell r).X :=
  Full.rows z.C.activeSlots

theorem positions : (z.evalCell r).D.positions = z.C.activeRows.map (rows z r) := rfl

theorem generators : (z.evalCell r).D.ambient = (z.evalCell r).Y.generating
    (z.evalCell r).D.positions (z.evalCell r).D.localList := rfl

theorem plain (a : (z.evalCell r).X) :
    ¬ (z.evalCell r).Y.letter ((z.evalCell r).Y.color a) := by
  obtain ⟨a,rfl⟩ := (rows z r).surjective a
  exact Bool.false_ne_true

abbrev anchor (a : z.C.activeSlots) := (z.C.rawOrbit r).anchor a
abbrev kind (a : z.C.activeSlots) := (z.C.rawOrbit r).kind a

theorem sameColor (a b : z.C.activeSlots) :
    (z.evalCell r).Y.color (rows z r a) = (z.evalCell r).Y.color (rows z r b) ↔
      anchor z r a = anchor z r b :=
  ⟨fun h => congrArg Subtype.val (Sum.inl.inj h),fun h => congrArg Sum.inl (Subtype.ext h)⟩

abbrev factor (j : (z.C.rawOrbit r).Rep) := z.C.localFactor z.main ((z.C.rawOrbit r).embed j)
abbrev types := fun j => (factor z r j).H
abbrev lists := fun j => (factor z r j).roster

def insert (j : (z.C.rawOrbit r).Rep) : types z r j →* (z.evalCell r).G :=
  LocalProduct.insert (types z r) j

theorem localValues (a : z.C.activeSlots) :
    Header.values (z.evalCell r) (rows z r a) =
      (lists z r (kind z r a)).map (insert z r (kind z r a)) := by
  change (((LocalProduct.localList (types z r) (lists z r) (kind z r a)).dedup).map
    Subtype.val) = _
  have nd := Mixed.Order.products (types z r) (lists z r)
    (fun j => z.uniqueFactor ((z.C.rawOrbit r).embed j)) (kind z r a)
  rw [nd.dedup,LocalProduct.localList,List.map_map]
  rfl

theorem copies (a b : (z.evalCell r).X)
    (h : (z.evalCell r).Y.color a = (z.evalCell r).Y.color b) :
    Header.values (z.evalCell r) a = Header.values (z.evalCell r) b := by
  obtain ⟨a,rfl⟩ := (rows z r).surjective a
  obtain ⟨b,rfl⟩ := (rows z r).surjective b
  have e : kind z r a = kind z r b := Subtype.ext ((sameColor z r a b).mp h)
  rw [localValues,localValues,e]

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
