import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Fourth
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Scheme

/-!
# Preserving each selected label in the fourth power

On an active factor we keep the entire fourth power. On an elementary
factor the independent motion is the identity. Thus it commutes with
every fixed projection, including on non-pure tensors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Independent
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    (w : Route π) (a : Label S L)

abbrev labelSlots (i : X ⊕ J) := (parts S L i).W (a i)

def labelMaps : ∀ i, labelSlots S L a ((w.extend J).source i) ≃ₗ[F] labelSlots S L a i
  | .inl x => fourth F ((w.extend J).lift S.motion rfl (.inl x))
  | .inr j => LinearEquiv.refl F (labelSlots S L a (.inr j))

theorem labelMaps_active (v : ∀ i, labelSlots S L a i) (x : X) :
    labelMaps S L w a (.inl x) (v (.inl (w.source x))) =
      (moving S).fourth.move (w.letter x) (fun k => v (.inl k)) x :=
  (w.extend J).four_slot S.motion rfl
    (expand (fun i => FourthPower.Space F (V i)) (fun k => v (.inl k))) (.inl x)

theorem labelMaps_project (v : ∀ i, FourthPower.Space F (V i)) (i : X ⊕ J) :
    (parts S L i).q (a i) (S.motion.fourth.move ((w.extend J).letter i) v i) =
      labelMaps S L w a i
        ((parts S L ((w.extend J).source i)).q (a ((w.extend J).source i))
          (v ((w.extend J).source i))) := by
  cases i with
  | inl x => exact ((w.extend J).four_slot S.motion rfl v (.inl x)).symm
  | inr j =>
    exact congrArg ((parts S L (.inr j)).q (a (.inr j)))
      (S.motion.fourth.one (.inr j) v)

abbrev labelAction := permute F (labelSlots S L a) (w.extend J).source (labelMaps S L w a)

theorem project_four (u : ⨂[F] i, FourthPower.Space F (V i)) :
    Pieces.project (parts S L) a ((w.extend J).four S.motion rfl u) =
      labelAction S L w a (Pieces.project (parts S L) a u) := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod b v =>
    erw [map_smul,map_smul,map_smul,map_smul,Route.four_pure,Pieces.project_pure,
      Pieces.project_pure,labelAction,permute_tprod]
    exact congrArg (fun f => b • PiTensorProduct.tprod F f) (funext (labelMaps_project S L w a v))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

theorem projection_four (u : FourthPower.Space F U) :
    (scheme S L).projection a (fourth F ((w.extend J).operator S) u) =
      labelAction S L w a ((scheme S L).projection a u) := by
  change Pieces.project (parts S L) a
    (grouped F V (fourth F S.realization.choose (fourth F ((w.extend J).operator S) u))) = _
  rw [Route.regroup,project_four]
  rfl

end GI.Vector.Coordinates.Join.Quartic

