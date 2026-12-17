import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Basis

/-!
# Pulling the projected action back to native coordinates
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
    (r : Independent.Route π) (hr : r = modelRoute S L hk i T xs hxs pick w)
    {n : ℕ} (b : Basis (Fin n) F ((scheme S L).family.W ((scheme S L).family.numbering i)))
    {U : Type} [AddCommGroup U] [Module F U] (e : U ≃ₗ[F] F ⊗[N.powerBase.K] N.V)
    (u : U ≃ₗ[F] U) (he : ∀ z, e (u z) = (r.extend J).operator S (e z))

include hp hr he in
set_option maxHeartbeats 800000 in
theorem project_native :
    ∃ c : Fˣ, ∀ v, (scheme S L).family.q ((scheme S L).family.numbering i)
        (fourth F e (fourth F u v)) =
      (c : F) • ((model S L hk i T xs hxs hnd hsize).inBasis b).onWreath w
        ((scheme S L).family.q ((scheme S L).family.numbering i) (fourth F e v)) := by
  obtain ⟨c,hc⟩ := project_basis S L hk i T xs hxs pick w hp hnd hsize r hr b
  refine ⟨c,fun v => ?_⟩
  exact (congrArg ((scheme S L).family.q ((scheme S L).family.numbering i))
    (Independent.fourth_square e u ((r.extend J).operator S) he v)).trans (hc _)

end GI.Vector.Coordinates.Join.Quartic
