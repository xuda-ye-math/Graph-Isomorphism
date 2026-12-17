import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Factor

/-!
# The selected projective representation

Comparing the two projective structures first avoids any need to expand
the tensor operator when evaluating a wreath element. A representative
in the original group is required only for the individual moving slots.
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

variable (w : (SlotOrbit.Full.layout (modelOrbit S L hk i xs hxs)
      (modelGroups S L hk i T xs hxs)).ambient)
    (hp : ∀ x a, (T x).read (pick x a) = a)

variable (hnd : xs.Nodup) (hsize : 2 ^ Fintype.card X ≤ N.action.weight)

abbrev operatorAt :=
  fullMap (π := π) (H := (scheme S L).stabilizerOver hk i)
    S L ((scheme S L).family.numbering i)
    (modelOrbit S L hk i xs hxs) (modelGroups S L hk i T xs hxs) w
    ((scheme S L).numberedMotion hk i) (fun _ _ => rfl) (modelActions S L hk i T xs hxs)

def selectedProjective :=
  fullProjective (π := π) (H := (scheme S L).stabilizerOver hk i)
    S L ((scheme S L).family.numbering i)
    (modelOrbit S L hk i xs hxs) (modelGroups S L hk i T xs hxs)
    ((scheme S L).numberedMotion hk i) (fun _ _ => rfl) (modelActions S L hk i T xs hxs)

theorem model_same :
    (model S L hk i T xs hxs hnd hsize).wreathProjective =
      selectedProjective S L hk i T xs hxs := rfl

include hp in
theorem modelFactor : witness
    (labelAction S L (modelRoute S L hk i T xs hxs pick w)
      ((scheme S L).family.numbering i))
    (operatorAt S L hk i T xs hxs w) := by
  have h := full_factor (π := π) (H := (scheme S L).stabilizerOver hk i)
    S L ((scheme S L).family.numbering i)
    (modelOrbit S L hk i xs hxs) (modelGroups S L hk i T xs hxs) w
    (modelRead S L hk i T xs hxs pick)
  have t := h ((scheme S L).numberedMotion hk i) (fun _ _ => rfl) (modelActions S L hk i T xs hxs)
  have s := t (full_move S L hk i) (modelCompare S L hk i T xs hxs pick hp)
  exact s (lines S L i)

end GI.Vector.Coordinates.Join.Quartic
