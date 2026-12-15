import GITheory.Group.Classification.Maroti

/-!
# Interface test for the almost simple dispatch

The external catalog is left arbitrary. Four named entries with degrees
11, 12, 23 and 24 suffice. The approach uses only the two dispatch results
in the signature at Maróti revision 024b9e6b063e6f74f60025cf52f70a0578f1eca0.
The external library is not a dependency of this verification.
-/

namespace GI.Verify.Maroti

open Equiv Simple

def onSubsets {m k : ℕ} (h : Perm (Fin m)) :
    Perm {s : Finset (Fin m) // s.card = k} where
  toFun s := ⟨s.val.map h.toEmbedding,by simp [s.property]⟩
  invFun s := ⟨s.val.map h.symm.toEmbedding,by simp [s.property]⟩
  left_inv := fun _ => Subtype.ext (by simp [Finset.map_map])
  right_inv := fun _ => Subtype.ext (by simp [Finset.map_map])

example {m k : ℕ} (h : Perm (Fin m)) : onSubsets (k := k) h = Maroti.subsetAction h := rfl

variable {I : Type} (a b c d : I) (Sporadic : I → Type) [∀ i, Group (Sporadic i)]

def mathieu (X : Type) (G : Subgroup (Perm X)) : Prop :=
  ∃ s ∈ [(a,11),(b,12),(c,23),(d,24)], Nat.card X = s.2 ∧
    MulAction.IsMultiplyPretransitive G X 4 ∧ Nonempty (G ≃* Sporadic s.1)

theorem dispatch
    (primitive : ∀ (X : Type) [Finite X] (G : Subgroup (Perm X)) (S : Type) [Group S],
      MulAction.IsPreprimitive G X →
      (∃ N : Subgroup (Perm X), N ≤ G ∧ (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
        IsSimpleGroup N ∧ (∃ x y : N, x * y ≠ y * x) ∧
        (∀ g ∈ G, (∀ n ∈ N, g * n = n * g) → g = 1) ∧ Nonempty (N ≃* S)) →
      (∃ (m k : ℕ) (e : X ≃ {A : Finset (Fin m) // A.card = k}), 5 ≤ m ∧
        (∀ g ∈ G, ∃ h : Perm (Fin m), e.permCongr g = onSubsets h) ∧
        ∀ t : alternatingGroup (Fin m), e.symm.permCongr (onSubsets t) ∈ G) ∨
      mathieu a b c d Sporadic X G ∨
      Nat.card G ≤ Nat.card X * ∏ j ∈ Finset.range (Nat.log 2 (Nat.card X)), (Nat.card X - 2^j))
    (automorphisms : ∀ (S : Type) [Group S] [Finite S],
      (IsSimpleGroup S ∧ ∃ x y : S, x * y ≠ y * x) → Nat.card (MulAut S) ≤ Nat.card S ^ 2)
    (n : ℕ) : ExceptionalAut.{0} n 8 := by
  refine Maroti.AlmostSimpleCase.aut (M := mathieu a b c d Sporadic)
    primitive ?_ automorphisms
  rintro X _ G ⟨s,hs,hcard,_⟩
  rw [hcard]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> norm_num

#print axioms GI.EmbedsSym.primitive
#print axioms GI.Simple.Maroti.SubsetCase.alternating
#print axioms GI.Simple.Maroti.AlmostSimpleCase.aut
#print axioms dispatch

end GI.Verify.Maroti

