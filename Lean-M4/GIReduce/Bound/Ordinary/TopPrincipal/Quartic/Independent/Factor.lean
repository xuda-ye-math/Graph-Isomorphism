import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Apply

/-!
# The projective representation carried by the moving factors
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

variable {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ)

def wreathProjective := D.formal.model

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Independent
open scoped TensorProduct
open SlotOrbit.Full
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {F G U X J K : Type} [Field F] [Group G] [Group K] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    (a : Label S L) [Fintype X] [DecidableEq X] [Fintype J]
    {H : Subgroup G} (O : SlotOrbit (π.comp H.subtype))
    (B : O.Rep → Subgroup K) (w : (layout O B).ambient)
    (u : ∀ j, B j → SlotOrbit.Fix π (O.embed j))
    (M : TensorMotion F (labelSlots S L a) H)
    (hp : ∀ g x, M.π g (.inl x) = .inl (π g.val x))
    (R : ∀ j, Normalized F (B j) (FourthPower.Space F (V (.inl (O.embed j)))))
    (hm : ∀ (g : H) (v : ∀ i, labelSlots S L a i) x, M.move g v (.inl x) =
      (moving S).fourth.move g.val (fun k => v (.inl k)) x)
    (hr : ∀ j (b : B j), ∃ c : Fˣ, ∀ v,
      (moving S).fourth.move (u j b).val v (O.embed j) =
      (c : F) • (R j).act b (v (O.embed j)))
    (line : ∀ i, ¬active i → labelSlots S L a i ≃ₗ[F] F)

def witness {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (u v : A ≃ₗ[F] A) : Prop :=
  ∃ c : Fˣ, ∀ t, u t = (c : F) • v t

def fullProjective := (onLabel O B M hp R).extension.projective

abbrev fullMap := (onLabel O B M hp R).extension.operator w

include hm hr line in
theorem full_factor :
    witness (labelAction S L (route O B w u) a) (fullMap S L a O B w M hp R) :=
  @SlotOrbit.Full.factor_rows X G K _ _ _ _ π H O B w u J F _ (labelSlots S L a)
    (fun x => (parts S L x).add (a x)) (fun x => (parts S L x).module (a x))
    M hp (moving S).fourth R hm hr _ (labelMaps S L (route O B w u) a)
    (labelMaps_active S L (route O B w u) a) line

end GI.Vector.Coordinates.Join.Quartic
