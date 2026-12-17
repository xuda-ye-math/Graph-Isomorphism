import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Action
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Label

/-!
# Independent routes for the local model of a numbered label

The product coordinate is read through the inverse of the corresponding
single-factor inclusion. An original stabilizer representative is enough,
without a label-stabilizer lift of that individual coordinate.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {X J : Type} {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    (hk : Fintype.card (scheme S L).family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card (scheme S L).family.I))
    (T : ∀ j, (moving S).LocalSlot j ℓ)
    (xs : List X) (hxs : ∀ x, x ∈ xs)
    (pick : ∀ x, (T x).H → SlotOrbit.Fix π x)

abbrev modelOrbit :=
  SlotOrbit.scan (restricted S L hk i) ((scheme S L).labelGens hk i)
    ((scheme S L).labelGens_top hk i) xs hxs

abbrev modelFactors (j : (modelOrbit S L hk i xs hxs).Rep) :=
  (T ((modelOrbit S L hk i xs hxs).embed j)).H

abbrev modelGroups := LocalProduct.groups (modelFactors S L hk i T xs hxs)

abbrev modelRead (j : (modelOrbit S L hk i xs hxs).Rep)
    (a : modelGroups S L hk i T xs hxs j) :=
  pick ((modelOrbit S L hk i xs hxs).embed j)
    ((LocalProduct.iso (modelFactors S L hk i T xs hxs) j).symm a)

abbrev modelActions :=
  LocalProduct.action (modelFactors S L hk i T xs hxs)
    (fun j => (T ((modelOrbit S L hk i xs hxs).embed j)).action)

variable (w : (SlotOrbit.Full.layout (modelOrbit S L hk i xs hxs)
      (modelGroups S L hk i T xs hxs)).ambient)
    (hp : ∀ x a, (T x).read (pick x a) = a)

def modelRoute : Independent.Route π :=
  SlotOrbit.Full.route (π := π) (H := (scheme S L).stabilizerOver hk i)
    (modelOrbit S L hk i xs hxs) (modelGroups S L hk i T xs hxs) w
    (modelRead S L hk i T xs hxs pick)

include hp in
theorem modelCompare (j : (modelOrbit S L hk i xs hxs).Rep)
    (a : modelGroups S L hk i T xs hxs j) :
    let k := (modelOrbit S L hk i xs hxs).embed j
    ∃ c : Fˣ, ∀ v, (moving S).fourth.move
      (modelRead S L hk i T xs hxs pick j a).val v k =
        (c : F) • (modelActions S L hk i T xs hxs j).act a (v k) := by
  let k := (modelOrbit S L hk i xs hxs).embed j
  let g := (LocalProduct.iso (modelFactors S L hk i T xs hxs) j).symm a
  obtain ⟨c,hc⟩ := (T k).compare (pick k g)
  rw [hp] at hc
  exact ⟨c,hc⟩

end GI.Vector.Coordinates.Join.Quartic

