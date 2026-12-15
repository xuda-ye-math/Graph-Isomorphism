import GITheory.Group.Classification.Matrix

/-!
# Independent checks on the exceptional alternatives

The permutation sets are arbitrary finite types. The examples include
the smallest parameters of both explicit families and a diagonal
twist over a field of characteristic two, followed by the full
central quotient. The last two checks separate the exhaustive
structural input from the automorphism conclusion.
-/

namespace GI.Verification.ClassificationAudit

open Chevalley Simple
open scoped MatrixGroups
universe u
variable {X : Type*} [Finite X]

private theorem embedding {A : Type*} [Group A]
    (f : A →* Equiv.Perm X) (hf : Function.Injective f) :
    EmbedsSym (Nat.card X) A :=
  let e := (Finite.equivFin X).permCongrHom
  ⟨e.toMonoidHom.comp f,e.injective.comp hf⟩

theorem suzuki (m : ℕ)
    (f : Suzuki.standard m →* Equiv.Perm X) (hf : Function.Injective f) :
    2^(2*m+1) ≤ 2 * Nat.card X ∧
    Nat.card (Suzuki.standard m) ≤ (2*Nat.card X)^16 := by
  have h := (embedding f hf).field_size (Suzuki.standard_root m) (by decide)
  exact ⟨(GaloisField.card 2 (2*m+1) (by omega)).symm.le.trans h,
    (Suzuki.order _).trans (Nat.pow_le_pow_left h _)⟩

theorem ree (m : ℕ)
    (f : Ree.standard m →* Equiv.Perm X) (hf : Function.Injective f) :
    3^(2*m+1) ≤ Nat.card X ∧ Nat.card (Ree.standard m) ≤ Nat.card X^49 := by
  have h := (embedding f hf).field_size (Ree.standard_root m) (by decide)
  rw [one_mul] at h
  exact ⟨(GaloisField.card 3 (2*m+1) (by omega)).symm.le.trans h,
    (Ree.order _).trans (Nat.pow_le_pow_left h _)⟩

abbrev M := Ambient (ZMod 2) (ZMod 2) (ZMod 2)
abbrev swapped := fixed (MulEquiv.prodComm : M × M ≃* M × M)

/-- The additive parameter is still visible in the most degenerate
case for torus conjugation. Over this field every unit is one. -/
theorem diagonal : PowerScalars (swapped ⧸ Subgroup.center swapped) (ZMod 2) 2 := by
  let j := MonoidHom.inl M M
  have hi : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have hw := (root_witness (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (ZMod 2)).map j hi
  have hs : Diagram (MulEquiv.prodComm : M × M ≃* M × M) j.range := by
    refine Or.inr ⟨fun _ _ => rfl,?_⟩
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    change (a,(1 : M)) * (1,b) = (1,b) * (a,1)
    simp
  exact hw.power (B := j.range) (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩) ⟨_,rfl⟩ hs
    (QuotientGroup.mk' (Subgroup.center swapped)) (QuotientGroup.ker_mk' _).le

theorem numerical (T : Type u) [Group T]
    (h : Nat.card T ≤ 2^248 ∨ SuzukiFamily.{u,0} T ∨ SmallRee.{u,0} T ∨
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (t : ExceptionalType),
        Nat.card T ≤ t.polynomial (Nat.card F) ∧ ∃ f : SL(2,F) →* T, f ≠ 1) :
    BoundedRoot.{u,0} T 248 := by
  rcases h with hs|hs|hr|⟨F,_,_,t,ho,f,hf⟩
  · exact .of_small hs
  · exact hs.bounded.mono (by decide)
  · exact hr.bounded.mono (by decide)
  · exact (t.linear ho f hf).mono t.exponent_le

theorem matrix (T : Type u) [Group T]
    (h : Nat.card T ≤ 2^248 ∨ SuzukiFamily.{u,0} T ∨
      SmallRee.{u,0} T ∨ AdjointMatrix.{u,0} T 61504) :
    BoundedRoot.{u,0} T 61504 :=
  ExceptionalMatrix.bounded h

end GI.Verification.ClassificationAudit

#print axioms GI.Verification.ClassificationAudit.suzuki
#print axioms GI.Verification.ClassificationAudit.ree
#print axioms GI.Verification.ClassificationAudit.diagonal
#print axioms GI.Verification.ClassificationAudit.numerical
#print axioms GI.Verification.ClassificationAudit.matrix
#print axioms GI.Simple.SizeCase.of_mixed
