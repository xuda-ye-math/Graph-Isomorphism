import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Project

/-!
# Substitution of independently named routes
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

include hp in
theorem project_route (r : Independent.Route π) (hr : r = modelRoute S L hk i T xs hxs pick w) :
    ∃ c : Fˣ, ∀ v,
      (scheme S L).family.q ((scheme S L).family.numbering i)
        (fourth F ((r.extend J).operator S) v) =
      (c : F) • (model S L hk i T xs hxs hnd hsize).onWreath w
        ((scheme S L).family.q ((scheme S L).family.numbering i) v) := by
  subst r
  exact modelProjection S L hk i T xs hxs pick w hp hnd hsize

end GI.Vector.Coordinates.Join.Quartic
