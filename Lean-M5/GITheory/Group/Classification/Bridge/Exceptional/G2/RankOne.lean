import GITheory.Group.Classification.Bridge.Exceptional.G2.Frames
import GITheory.Group.Classification.Bridge.ReeF4.RankOne

/-!
# Two commuting copies of rank one in the adjoint representation

The same Weyl word with coefficients in the prime field works over
every field. Its image at the first node conjugates the copy at the
second node, and conversely. We compare the elementary generators
of these conjugates with the two reflected frames.
-/

noncomputable section
namespace GI.Simple.ExceptionalBridge.G2

open _root_.CFSG.Blueprint.Chevalley
open GeckBridge Geck Geck.Bruhat Matrix
open scoped MatrixGroups Classical

local instance : NeZero Tag.G2.rank := ⟨by decide⟩

variable (K : Type) [Field K] (i j : Fin Tag.G2.rank)

def word : SL(2,K) :=
  SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1 *
    SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) (-1) *
    SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1

theorem word_fixed (φ : K →+* K) : SpecialLinearGroup.map φ (word K) = word K := by
  have ht {u v : Fin 2} (h : u ≠ v) (c : K) :
      SpecialLinearGroup.map φ (SpecialLinearGroup.transvection h c) =
        SpecialLinearGroup.transvection h (φ c) := by
    ext x y
    simp [SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply, apply_ite φ]
  simp only [word, map_mul, ht, map_one, map_neg]

theorem ambient_word :
    ambient .G2 K (rankOne .G2 K i (word K)) = weyl (node .G2 i) (1 : Kˣ) := by
  rw [word, map_mul, map_mul, map_mul, map_mul,
    (ambient_x _ _ _).mpr (rankOne_x .G2 K i 1),
    (ambient_y _ _ _).mpr (rankOne_y .G2 K i (-1))]
  simp only [weyl, Units.val_one, inv_one]

def reflectedRank : SL(2,K) →* ModGL .G2 K :=
  (MulAut.conj (rankOne .G2 K i (word K))).toMonoidHom.comp (rankOne .G2 K j)

theorem reflectedRank_apply (g : SL(2,K)) :
    reflectedRank K i j g =
      rankOne .G2 K i (word K) * rankOne .G2 K j g * (rankOne .G2 K i (word K))⁻¹ := rfl

theorem reflectedRank_mem (g : SL(2,K)) : reflectedRank K i j g ∈ adjointGroup .G2 K :=
  let h := rankOne_mem .G2 K i (word K)
  Subgroup.mul_mem _ (Subgroup.mul_mem _ h (rankOne_mem .G2 K j g)) (Subgroup.inv_mem _ h)

theorem reflectedRank_ne_one : reflectedRank K i j ≠ 1 := by
  intro h
  apply rankOne_ne_one .G2 K j
  apply MonoidHom.ext
  intro g
  apply (MulAut.conj (rankOne .G2 K i (word K))).injective
  rw [MonoidHom.one_apply, map_one]
  exact DFunLike.congr_fun h g

theorem reflectedRank_induction (P : Rep (base .G2) K → Prop)
    (hg : ∀ s : Bool, ∀ a : K, P ((reflectedFrame K i j s).element a))
    (hm : ∀ x y, P x → P y → P (x * y)) (g : SL(2,K)) :
    P (ambient .G2 K (reflectedRank K i j g)) := by
  apply upper_lower_induction (fun z => P (ambient .G2 K (reflectedRank K i j z))) _ _ _ g
  · intro a
    rw [reflectedRank_apply, map_mul, map_mul, map_inv, ambient_word,
      (ambient_x _ _ _).mpr (rankOne_x .G2 K j a)]
    exact hg false a
  · intro a
    rw [reflectedRank_apply, map_mul, map_mul, map_inv, ambient_word,
      (ambient_y _ _ _).mpr (rankOne_y .G2 K j a)]
    exact hg true a
  · intro x y hx hy
    rw [map_mul, map_mul]
    exact hm _ _ hx hy

theorem reflectedRank_commute (g k : SL(2,K)) :
    Commute (reflectedRank K 0 1 g) (reflectedRank K 1 0 k) := by
  have ha : Commute (ambient .G2 K (reflectedRank K 0 1 g))
      (ambient .G2 K (reflectedRank K 1 0 k)) := by
    apply reflectedRank_induction K 0 1
      (fun x => Commute x (ambient .G2 K (reflectedRank K 1 0 k))) _
      (fun _ _ hx hy => hx.mul_left hy) g
    intro s u
    apply reflectedRank_induction K 1 0 (Commute ((reflectedFrame K 0 1 s).element u)) _
      (fun _ _ hx hy => hx.mul_right hy) k
    exact fun t v => reflectedFrame_commute s t u v
  apply (ambient .G2 K).injective
  rw [map_mul, map_mul]
  exact ha

end GI.Simple.ExceptionalBridge.G2
end
