import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Action

/-!
# A single quotient uses a permutation and one sign

For a setwise stabilizer, read the permutation on the retained set
and the sign on its complement. Their common kernel consists exactly
of the even permutations outside the retained set.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating.Slot

open Equiv GI.Vector.Source.Atoms

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {S : Slot F V} (B : S.Label) (J : Subgroup (Perm S.Ω))

abbrev constant : Fin 4 → S.Label := fun _ => B

abbrev setwise := stabilizer (sets (constant B)) J

theorem mem_setwise (g : Perm S.Ω) :
    g ∈ setwise B J ↔ g ∈ J ∧ ∀ x, g x ∈ B.val ↔ x ∈ B.val := by
  rw [setwise,mem_stabilizer]
  exact ⟨fun h => ⟨h.1,h.2 0⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

def inside : setwise B J →* Perm B.val where
  toFun g := g.val.subtypePerm ((mem_setwise B J _).mp g.property).2
  map_one' := Perm.ext fun _ => rfl
  map_mul' _ _ := Perm.ext fun _ => rfl

def outside : setwise B J →* Perm {x // x ∉ B.val} where
  toFun g := g.val.subtypePerm (p := fun x => x ∉ B.val)
    (fun x => not_congr (((mem_setwise B J _).mp g.property).2 x))
  map_one' := Perm.ext fun _ => rfl
  map_mul' _ _ := Perm.ext fun _ => rfl

def readSingle : setwise B J →* Perm B.val × ℤˣ :=
  (inside B J).prod (Perm.sign.comp (outside B J))

abbrev singleImage := (readSingle B J).range

def toSingle : setwise B J →* singleImage B J := (readSingle B J).rangeRestrict

theorem single_surjective : Function.Surjective (toSingle B J) :=
  (readSingle B J).rangeRestrict_surjective

theorem outside_sign (g : setwise B J) (h : ∀ x ∈ B.val, g.val x = x) :
    Perm.sign (outside B J g) = Perm.sign g.val :=
  Perm.sign_subtypePerm g.val (p := fun x => x ∉ B.val)
    (fun x => not_congr (((mem_setwise B J _).mp g.property).2 x))
    (fun x hx hm => hx (h x hm))

theorem single_kernel (g : setwise B J) :
    toSingle B J g = 1 ↔ ∃ a : alternatingGroup S.Ω, a.val = g.val ∧ a ∈ unused B.val := by
  constructor
  · intro h
    have he : readSingle B J g = 1 := congrArg Subtype.val h
    have hf (x : S.Ω) (hx : x ∈ B.val) : g.val x = x :=
      congrArg (fun y : Perm B.val × ℤˣ => (y.1 ⟨x,hx⟩).val) he
    have hs : Perm.sign g.val = 1 :=
      (outside_sign B J g hf).symm.trans (congrArg Prod.snd he)
    exact ⟨⟨g.val,Perm.mem_alternatingGroup.mpr hs⟩,rfl,(mem_unused B.val _).mpr hf⟩
  · rintro ⟨a,ha,h⟩
    have hf : ∀ x ∈ B.val, g.val x = x := by
      rw [← ha]
      exact (mem_unused B.val _).mp h
    apply Subtype.ext
    refine Prod.ext (Perm.ext fun x => Subtype.ext (hf x x.property)) ?_
    change Perm.sign (outside B J g) = 1
    rw [outside_sign B J g hf,← ha]
    exact Perm.mem_alternatingGroup.mp a.property

theorem single_order : Nat.card (singleImage B J) ≤ 2 * B.val.card.factorial := by
  refine (Subgroup.card_le_card_group _).trans ?_
  rw [Nat.card_prod,Nat.card_perm,Nat.card_eq_fintype_card (α := ℤˣ),
    Fintype.card_units_int,Nat.card_eq_fintype_card (α := ↥B.val),
    Fintype.card_coe,mul_comm]

namespace Extension

variable {J} (D : S.Extension J)

theorem single_scalar : Normalized.ScalarKernel (D.raw (constant B) 0) (toSingle B J) := by
  intro g hg
  obtain ⟨a,ha,h⟩ := (single_kernel B J g).mp hg
  obtain ⟨c,hc⟩ := D.complement B (original (constant B) J g) a ha h
  refine ⟨c,fun w => ?_⟩
  obtain ⟨v,rfl⟩ := S.pieces.onto B w
  exact (D.operator_eq (constant B) 0 g v).trans (hc v)

def single : Normalized F (singleImage B J) (S.pieces.W B) :=
  Normalized.quotient (D.raw (constant B) 0) (toSingle B J)
    (Function.surjInv (single_surjective B J))
    (Function.rightInverse_surjInv (single_surjective B J)) (D.single_scalar B)

theorem single_factor (g : setwise B J) :
    ∃ c : Fˣ, ∀ v, (D.single B).act (toSingle B J g) (S.pieces.q B v) =
      (c : F) • S.pieces.q B (D.τ.act (original (constant B) J g) v) := by
  obtain ⟨c,hc⟩ := Normalized.quotient_factor _ _ _ _ (D.single_scalar B) g
  refine ⟨c,fun v => ?_⟩
  exact (hc (S.pieces.q B v)).trans
    (congrArg ((c : F) • ·) (D.operator_eq (constant B) 0 g v))

end Extension
end GI.Vector.Coordinates.Alternating.Slot
