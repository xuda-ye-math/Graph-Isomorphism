import GITheory.Auxiliary.Radical.Forms

/-!
# The genuine linear action on the layer parameters

The cocycle correction uses the transported map. Using the original
map at this point would not give an action of the label group.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

/-- A triangular linear action from a family of corrections on the second factor. -/
def correctedAction {B D H : Type*} [Group H] [AddCommGroup B] [Module F B]
    [AddCommGroup D] [Module F D] (P : LinearRight F H B) (Q : LinearRight F H D)
    (c : H → D →ₗ[F] B) (hc : ∀ x, c 1 x = 0)
    (hm : ∀ i j x, c (i*j) (Q.act j x) = P.act j (c i x) + c j (Q.act j x)) :
    LinearRight F H (B × D) where
  act i :=
    { toFun := fun t => (P.act i t.1 - c i (Q.act i t.2),Q.act i t.2)
      map_add' := by
        intro t u
        simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,add_sub_add_comm]
      map_smul' := by
        intro a t
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
        exact Prod.ext (smul_sub _ _ _).symm rfl }
  act_one t := by
    change (P.act 1 t.1 - c 1 (Q.act 1 t.2),Q.act 1 t.2) = t
    rw [P.act_one,Q.act_one,hc,sub_zero]
  act_mul i j t := by
    refine Prod.ext ?_ (Q.act_mul i j t.2)
    change P.act (i*j) t.1 - c (i*j) (Q.act (i*j) t.2) =
      P.act j (P.act i t.1 - c i (Q.act i t.2)) - c j (Q.act j (Q.act i t.2))
    rw [P.act_mul,Q.act_mul,hm,sub_add_eq_sub_sub,map_sub]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

open Commutant

variable (s : L.Section) {a : G} {g h : L.motions}

instance formGroup : AddCommGroup (K.forms s) :=
  Submodule.addCommGroup (R := F) (M := L.V →ₗ[F] End F (W M)) (K.forms s)

instance finiteQuotient [Finite M] : Finite (W M) :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

instance finiteLayer [Finite M] : Finite L.V :=
  Finite.of_surjective _ L.repr

def maps : LinearRight F G (K.forms s) where
  act i := ((transport (K.choose i)).comp (K.forms s).subtype).codRestrict
    (K.forms s) (fun φ => K.stable s φ (K.full i))
  act_one φ := Subtype.ext (K.trivial s φ (K.full 1))
  act_mul i j φ := by
    apply Subtype.ext
    exact (K.independent s φ (K.full (i*j)) (K.mul (K.full i) (K.full j))).trans
      (transport_mul (K.choose i) (K.choose j) φ.val)

theorem maps_apply (hg : K.valid a g) (φ : K.forms s) (v : L.V) :
    ((K.maps s).act a φ).val v = rotate F (L.image g) (φ.val (L.act g⁻¹ v)) :=
  LinearMap.congr_fun (K.independent s φ (K.full a) hg) v

theorem maps_at (hg : K.valid a g) (φ : K.forms s) (v : L.V) :
    ((K.maps s).act a φ).val (L.act g v) = rotate F (L.image g) (φ.val v) := by
  rw [K.maps_apply s hg,← L.act_mul,mul_inv_cancel,L.act_one]

abbrev params := algebra K.coeff × K.forms s

variable [Finite M] {w : L.V} (hw : L.linear w = L.delta)

def baseAction : LinearRight F G (algebra K.coeff) := K.family.action

def correction (i : G) : K.forms s →ₗ[F] algebra K.coeff where
  toFun φ := ⟨φ.val (S.shift w i),K.shift_mem s φ hw i⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem correction_one (φ : K.forms s) : K.correction s hw 1 φ = 0 := by
  apply Subtype.ext
  change φ.val (S.shift w 1) = 0
  rw [S.shift_one w hw,map_zero]

theorem correction_mul (i j : G) (φ : K.forms s) :
    K.correction s hw (i*j) ((K.maps s).act j φ) =
    K.baseAction.act j (K.correction s hw i φ) +
      K.correction s hw j ((K.maps s).act j φ) := by
  apply Subtype.ext
  change ((K.maps s).act j φ).val (S.shift w (i*j)) =
    rotate F (L.image (K.choose j)) (φ.val (S.shift w i)) +
      ((K.maps s).act j φ).val (S.shift w j)
  rw [S.shift_mul w hw i (K.original (K.full j)),map_add,K.maps_at s (K.full j)]

def parameters : LinearRight F G (K.params s) :=
  correctedAction K.baseAction (K.maps s) (K.correction s hw)
    (K.correction_one s hw) (K.correction_mul s hw)

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
