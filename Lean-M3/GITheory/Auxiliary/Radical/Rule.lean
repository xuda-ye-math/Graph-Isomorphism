import GITheory.Auxiliary.Radical.Parameters
import GITheory.Auxiliary.Residue.FirstRule

/-!
# A conjugation problem for a matched radical layer

The operators at the source and the target share a common identity.
The shifted cocycle in the parameter action compensates for translation
at the target, so that the equation to test is linear in the parameters.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

open Commutant

variable (s : L.Section) {a : G} {g h : L.motions}


def evaluate (v : L.V) : K.params s →ₗ[F] End F (W M) where
  toFun t := t.1.val + t.2.val v
  map_add' t u := by
    change t.1.val + u.1.val + (t.2.val v + u.2.val v) = _
    exact add_add_add_comm _ _ _ _
  map_smul' c t := by
    change c • t.1.val + c • t.2.val v = c • (t.1.val + t.2.val v)
    rw [smul_add]

theorem evaluate_one (v : L.V) : K.evaluate s v (1,0) = 1 :=
  add_zero (1 : End F (W M))

variable [Finite M] {w : L.V} (hw : L.linear w = L.delta) (y : L.V)

def rule : Rule F G (K.params s) (End F (W M)) (End F (W M)) where
  action := K.parameters s hw
  left := K.evaluate s (-w)
  right := K.evaluate s y

theorem unital : (K.rule s hw y).Unital := by
  refine ⟨(1,0),K.evaluate_one s _,K.evaluate_one s _,fun i => ?_⟩
  change (K.baseAction.act i 1 - K.correction s hw i ((K.maps s).act i 0),
    (K.maps s).act i 0) = (1,0)
  rw [map_zero,map_zero]
  refine Prod.ext (Subtype.ext ?_) rfl
  change rotate F (L.image (K.choose i)) 1 - (0 : End F (W M)) = 1
  rw [sub_zero,rotate.identity]

theorem source (t : K.params s) :
    (K.rule s hw y).left t = t.1.val + t.2.val (-w) := rfl

theorem target (i : G) (t : K.params s) :
    (K.rule s hw y).right ((K.rule s hw y).action.act i t) =
      rotate F (L.image (K.choose i)) t.1.val +
        ((K.maps s).act i t.2).val (y - S.shift w i) := by
  change rotate F (L.image (K.choose i)) t.1.val -
    ((K.maps s).act i t.2).val (S.shift w i) + ((K.maps s).act i t.2).val y = _
  rw [map_sub,sub_add_eq_add_sub,add_sub_assoc]

theorem implements (i : G) (f : End F (W M)) :
    (K.rule s hw y).Implements i f ↔ Function.Bijective f ∧
      ∀ t : K.params s, ∀ x, f ((t.1.val + t.2.val (-w)) x) =
        (rotate F (L.image (K.choose i)) t.1.val +
          ((K.maps s).act i t.2).val (y - S.shift w i)) (f x) := by
  constructor
  · exact fun h => ⟨h.1,fun t x => by
      rw [← K.source s hw y,← K.target s hw y]
      exact h.2 t x⟩
  · rintro ⟨hf,hh⟩
    refine ⟨hf,fun t x => ?_⟩
    change f ((K.rule s hw y).left t x) =
      (K.rule s hw y).right ((K.rule s hw y).action.act i t) (f x)
    rw [K.source s hw y,K.target s hw y]
    exact hh t x

theorem on_base (i : G) {f : End F (W M)} (h : (K.rule s hw y).Implements i f) :
    Family.obeys K.coeff (L.image (K.choose i)) f := by
  intro t ht x
  simpa using ((K.implements s hw y i f).mp h).2 (⟨t,ht⟩,0) x

theorem on_form (i : G) {f : End F (W M)} (h : (K.rule s hw y).Implements i f)
    (φ : K.forms s) (x : W M) :
    f (φ.val (-w) x) = ((K.maps s).act i φ).val (y - S.shift w i) (f x) := by
  simpa using ((K.implements s hw y i f).mp h).2 (0,φ) x

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
