import GIReduce.Bound.Ordinary.Elementary.Coordinates.JoinedScheme
import GIReduce.Bound.Ordinary.Elementary.Coordinates.Selected
import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Checks

/-!
# Numbered coordinates of a selected tensor decomposition

The permutation and the projected local action are unchanged by the
addition of any number of fixed line slots. The complete tensor
decomposition and the permuted line bases are explicit inputs.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates GI.Vector.Source.Atoms Module

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d b R₀ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R₀}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (D : z.Presentation E) {J : Type} (W : J → Type)
    [∀ j, AddCommGroup (W j)] [∀ j, Module E (W j)]

def combined : z.family.I ⊕ J → Type
  | .inl i => D.V i
  | .inr j => W j

instance combined_add : ∀ k, AddCommGroup (D.combined W k)
  | .inl i => inferInstanceAs (AddCommGroup (Fin (D.n i) → E))
  | .inr j => inferInstanceAs (AddCommGroup (W j))

instance combined_module : ∀ k, Module E (D.combined W k)
  | .inl i => inferInstanceAs (Module E (Fin (D.n i) → E))
  | .inr j => inferInstanceAs (Module E (W j))

instance combined_dim [∀ j, Module.Finite E (W j)] : ∀ k, Module.Finite E (D.combined W k)
  | .inl i => inferInstanceAs (Module.Finite E (Fin (D.n i) → E))
  | .inr j => inferInstanceAs (Module.Finite E (W j))

variable {W} [∀ j, Module.Finite E (W j)] [Fintype J] [DecidableEq J]
    [DecidableEq z.family.I] {σ : ∀ j, Normalized E N.G (W j)}
    (u : D.Actions) (L : ∀ j, LineBasis (projectiveFour (σ j).toProjectiveRight))
    (R : Join.Realization (D.combined W) D.motion σ
      (FourthPower.change E N.powerBase.representation))

abbrev joinedBase : Decomposition (N.actionOver E) :=
  (Join.decomposition _ _ _ _ R).fourth

def joined : (D.joinedBase R).Scheme :=
  Join.scheme (D.simpleSlots u) L R

theorem joined_count :
    @Fintype.card (D.joined u L R).family.I (D.joined u L R).family.finite ≤ N.dimension ^ 132 :=
  by
    have hw := Join.count (V := D.combined W) (M := D.motion) (σ := σ)
      (D.simpleSlots u) L R
    rw [finrank_baseChange] at hw
    exact hw.trans (Nat.pow_le_pow_left N.powerBase.dim_le _)

abbrev joinedNumber := Fin (Fintype.card (D.joined u L R).family.I)

variable (i : D.joinedNumber u L R)

abbrev joinedLabel : (D.simpleSlots u).Label :=
  Join.simple (V := D.combined W) (M := D.motion) (σ := σ) (D.simpleSlots u) L ((D.joined u L R).family.numbering i)

abbrev joinedGroup := (D.joined u L R).stabilizerOver (D.joined_count u L R) i

theorem joined_fixed (g : D.joinedGroup u L R i) :
    (D.simpleSlots u).labels.act (D.joinedLabel u L R i) g.val = D.joinedLabel u L R i := by
  let T := D.joined u L R
  exact Join.simple_fixed (V := D.combined W) (M := D.motion) (σ := σ) (g := g.val) (D.simpleSlots u) L (T.family.numbering i)
    (T.family.stabilizer T.family.numbering i g).property

abbrev joined_atoms : z.AtomLabel (D.joinedGroup u L R i) :=
  D.atoms u (D.joinedLabel u L R i) _ (D.joined_fixed u L R i)

abbrev joinedMotion := (D.joined u L R).numberedMotion (D.joined_count u L R) i

theorem joined_move (g : D.joinedGroup u L R i) (x : z.family.I) :
    (D.joinedMotion u L R i).π g (.inl x) = .inl (z.π g.val x) := rfl

end GI.Vector.Affine.Frame.Selection.Presentation
