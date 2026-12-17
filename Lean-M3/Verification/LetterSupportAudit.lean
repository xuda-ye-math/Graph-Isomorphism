import GIReduce.Abelian.Letters.Build

/-!
# Independent audit of short alternating supports

The map to the product is surjective. Its kernel need only have
central image in the represented group. The coefficient field is
arbitrary and the space is finite-dimensional and nonzero. The
conclusion uses the actual preimage of the pointwise stabilizer.
-/

namespace GI.Verification.LetterSupportAudit

open Module
open scoped commutatorElement

variable {I H F V : Type*} [Fintype I] [Group H] [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [Nontrivial V]
    (m : I → ℕ) (q : H →* (∀ i, alternatingGroup (Fin (m i)))) (f : H →* (End F V)ˣ)

def stabilizer (b : ∀ i, Finset (Fin (m i))) : Subgroup H where
  carrier := {g | ∀ i, ∀ x ∈ b i, (q g i).val x = x}
  one_mem' := by intro i x _; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh i x hx
    rw [map_mul]
    change (q g i).val ((q h i).val x) = x
    rw [hh i x hx,hg i x hx]
  inv_mem' := by
    intro g hg i x hx
    rw [map_inv]
    change (q g i).val.symm x = x
    exact ((q g i).val.symm_apply_eq).mpr (hg i x hx).symm

theorem short_support (hm : ∀ i, 6 ≤ m i) (hq : Function.Surjective q)
    (hc : ∀ g ∈ q.ker, ∀ h, f g * f h = f h * f g) :
    ∃ b : ∀ i, Finset (Fin (m i)),
      (∑ i, (b i).card) ≤ 22 * Nat.clog 2 (finrank F V) ∧
      (∏ i, (m i).choose (b i).card) ≤ (finrank F V)^144 ∧
      ∃ v : V, v ≠ 0 ∧
        (∀ g ∈ stabilizer m q b, ∃ a ∈ q.ker, (f g : End F V) v = (f a : End F V) v) ∧
        (∀ g ∈ ⁅stabilizer m q b,stabilizer m q b⁆, (f g : End F V) v = v) := by
  classical
  choose rep hrep using hq
  let L : Abelian.Letters.Lift H (Abelian.Letters.Alt m) (End F V) :=
    ⟨f,q,rep,hrep,fun g h => hc g h⟩
  let S := Abelian.Letters.shortSupport L hm
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp S.nonzero
  refine ⟨S.letters,S.size,S.labels,S.op x,hx,fun g hg => S.projective x g hg,?_⟩
  exact fun g hg => DFunLike.congr_fun
    (show (f g : End F V) * S.op = S.op from S.stable hg) x

theorem scalar_kernel (hm : ∀ i, 6 ≤ m i) (hq : Function.Surjective q)
    (hc : ∀ g ∈ q.ker, ∃ a : Fˣ, ∀ v, (f g : End F V) v = (a : F) • v) :
    ∃ b : ∀ i, Finset (Fin (m i)),
      (∑ i, (b i).card) ≤ 22 * Nat.clog 2 (finrank F V) ∧
      (∏ i, (m i).choose (b i).card) ≤ (finrank F V)^144 ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ stabilizer m q b, ∃ a : Fˣ, (f g : End F V) v = (a : F) • v := by
  have he : ∀ g ∈ q.ker, ∀ h, f g * f h = f h * f g := by
    intro g hg h
    obtain ⟨a,ha⟩ := hc g hg
    apply Units.ext
    apply LinearMap.ext
    intro v
    rw [Units.val_mul,Units.val_mul,mul_apply_eq_comp,mul_apply_eq_comp,ha,ha,map_smul]
  obtain ⟨b,hb,hn,v,hv,hs,_⟩ := short_support m q f hm hq he
  refine ⟨b,hb,hn,v,hv,?_⟩
  intro g hg
  obtain ⟨u,hu,h⟩ := hs g hg
  obtain ⟨a,ha⟩ := hc u hu
  exact ⟨a,h.trans (ha v)⟩

#print axioms short_support
#print axioms scalar_kernel
#print axioms GI.Abelian.Letters.extract_visits

end GI.Verification.LetterSupportAudit
