import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Displayed

/-!
# Projective image tests forget the auxiliary matrix coordinates

The truth value of the test depends only on the scalar kernel. The
ordered roster and the representative of each quotient element therefore
ignore the basis used to test membership. The order of the original
generators is held fixed.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module GI.FiniteAlgebra

namespace ProjectiveImage

variable {G F V : Type} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (σ : ProjectiveRight F G V) {n m : ℕ} (b : Basis (Fin n) F (End F V))
    (c : Basis (Fin m) F (End F V)) [DecidableEq F]

theorem test_scalar (g : G) :
    test σ b g = true ↔ ∃ a : Fˣ, ∀ x, σ.act g x = (a : F) • x :=
  (test_eq σ b g).trans (ChiefSection.in_kernel_iff σ g)

theorem test_unique (p : G → Bool) (hp : ∀ g, p g = true ↔ g ∈ (image σ).ker) :
    test σ b = p := by
  funext g
  exact Bool.eq_iff_iff.mpr ((test_eq σ b g).trans (hp g).symm)

theorem test_basis : test σ b = test σ c :=
  test_unique σ b _ (test_eq σ c)

variable [Finite G] (s : List G) (hs : listGroup s = ⊤) (cap : ℕ)
    (hi : Nat.card (image σ).range ≤ cap)

theorem action_basis : action σ b s hs cap hi = action σ c s hs cap hi := by
  unfold action
  congr 1
  congr 1
  exact test_basis σ b c
  exact proof_irrel_heq _ _
  exact Subsingleton.elim _ _

end ProjectiveImage

namespace TensorMotion

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (i : X)
    [Fintype X] [DecidableEq X] (s : List G) (hs : listGroup s = ⊤)
    [Finite G] [DecidableEq F] {n m ℓ : ℕ}
    (b : Basis (Fin n) F (End F (V i))) (c : Basis (Fin m) F (End F (V i)))
    (hi : Nat.card (ProjectiveImage.image (M.slotAction i)).range ≤ 2 ^ ℓ)

theorem localSlot_basis :
    M.localSlot i s hs b hi = M.localSlot i s hs c hi := by
  unfold localSlot
  simp only [ProjectiveImage.action_basis _ b c]
  congr 1
  congr 1
  exact ProjectiveImage.test_basis _ _ _

end TensorMotion
end GI.Vector.Coordinates

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {X J : Type} {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hπ : N.action.left.ker ≤ π.ker) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (hm : ∀ i : X, 2 ≤ finrank F (V (.inl i)))
    (hi : ∀ i, Nat.card (ProjectiveImage.image ((moving S).slotAction i)).range ≤ 2 ^ ℓ)

variable (s : List X) (full : ∀ i, i ∈ s) (uniq : s.Nodup)
    {a b : X → ℕ}
    (u : ∀ i, Basis (Fin (a i)) F (End F (V (.inl i))))
    (v : ∀ i, Basis (Fin (b i)) F (End F (V (.inl i))))

theorem displayedRelative_basis (labels : (scheme S L).family.LabelBases) :
    displayedRelative S L e hl hd hπ hs hn hm hi s full uniq u labels =
      displayedRelative S L e hl hd hπ hs hn hm hi s full uniq v labels := by
  have he :
      (fun j => (moving S).localSlot j N.gens N.generated (u j) (hi j)) =
      (fun j => (moving S).localSlot j N.gens N.generated (v j) (hi j)) :=
    funext fun j => (moving S).localSlot_basis j _ _ _ _ _
  unfold displayedRelative
  apply Subtype.ext
  simp only [he]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun z => z.roster.length) (congrFun he i))

end GI.Vector.Coordinates.Join.Quartic
