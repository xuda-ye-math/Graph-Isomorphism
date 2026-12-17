import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Native

/-!
# Keeping the projective map intact in a change of coordinates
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

def RespectsProjection {U V W G F : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (u : U ≃ₗ[F] U) (e : FourthPower.Space F U ≃ₗ[F] V) (q : V →ₗ[F] W)
    (P : ProjectiveRight F G W) (w : G) : Prop :=
  ∃ c : Fˣ, ∀ z, q (e (fourth F u z)) = (c : F) • P.act w (q (e z))

include hp hr he in
theorem project_native_map :
    RespectsProjection u (fourth F e) ((scheme S L).family.q ((scheme S L).family.numbering i))
      ((model S L hk i T xs hxs hnd hsize).inBasis b).wreathProjective w :=
  project_native S L hk i T xs hxs pick w hp hnd hsize r hr b e u he

end GI.Vector.Coordinates.Join.Quartic
