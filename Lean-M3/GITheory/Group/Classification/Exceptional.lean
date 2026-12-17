import GITheory.Group.Classification.Orders
import GITheory.Group.Classification.Estimate
import GITheory.Group.Suzuki.Twist

/-!
# Linking exceptional order and subgroup data to the structural test

The numerical and group-theoretic inputs are independent. In
particular, one can replace an exact order formula by any suitable
upper bound, and an embedded SL₂ by a nontrivial image.
-/

namespace GI.Simple

open scoped MatrixGroups
universe u v
variable {T : Type u} [Group T] {F : Type v} [Field F] [Finite F]
  {d a b : ℕ}

theorem ExceptionalType.bounded (t : ExceptionalType)
    (ht : Nat.card T ≤ t.polynomial (Nat.card F)) (h : PowerScalars T F 2) :
    BoundedRoot.{u,v} T t.exponent :=
  .of_field h (ht.trans (t.bound Nat.card_pos))

theorem ExceptionalType.linear (t : ExceptionalType)
    (ht : Nat.card T ≤ t.polynomial (Nat.card F)) (f : SL(2,F) →* T) (hf : f ≠ 1) :
    BoundedRoot.{u,v} T t.exponent :=
  t.bounded ht (LinearRoot.power_of_ne f hf)

theorem ExceptionalType.degree [Finite T] [Nontrivial T] (t : ExceptionalType)
    (ht : Nat.card T ≤ t.polynomial (Nat.card F)) (h : PowerScalars T F 2)
    (hd : EmbedsSym d T) :
    Nat.card F ≤ 2*d ∧ Nat.card T ≤ d^(2*t.exponent) :=
  ⟨hd.field_size h (by decide),(t.bounded ht h).order hd⟩

/-- A matrix-size route independent of the order-polynomial table. -/
theorem BoundedRoot.of_matrix {G I : Type*} [Group G] [Finite G] [Finite I]
    (m : G → Matrix I I F) (hm : Function.Injective m)
    (p : G →* T) (hp : Function.Surjective p) (h : PowerScalars T F 2)
    (hi : Nat.card I ≤ a) : BoundedRoot.{u,v} T (a^2) := by
  have hh := (Nat.card_le_card_of_surjective p hp).trans
    (Nat.card_le_card_of_injective m hm)
  rw [Matrix.card_matrix] at hh
  apply of_field h
  rw [pow_two]
  exact hh.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hi hi))

/-- An explicit sufficient collection of structural cases. These
alternatives are only inputs to a conditional theorem. -/
def ExceptionalData (T : Type u) [Group T] : Prop :=
  Nat.card T ≤ 2^248 ∨ SuzukiFamily.{u,0} T ∨
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (t : ExceptionalType),
      Nat.card T ≤ t.polynomial (Nat.card F) ∧
      ((∃ f : SL(2,F) →* T, f ≠ 1) ∨ PowerScalars T F 2)

theorem ExceptionalData.bounded (h : ExceptionalData T) : BoundedRoot.{u,0} T 248 := by
  rcases h with h|h|⟨F,_,_,t,ht,h⟩
  · exact .of_small h
  · exact h.bounded.mono (by decide)
  · rcases h with ⟨f,hf⟩|h
    · exact (t.linear ht f hf).mono t.exponent_le
    · exact (t.bounded ht h).mono t.exponent_le

theorem ExceptionalData.sizeCase (h : ExceptionalData T) : SizeCase T 248 :=
  Or.inr (Or.inr h.bounded)

end GI.Simple
