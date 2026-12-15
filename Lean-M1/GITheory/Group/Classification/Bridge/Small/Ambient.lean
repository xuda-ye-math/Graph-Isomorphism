import GITheory.Group.Classification.Bridge.Small.Dispatch

/-!
# Six sporadic cases from the ambient representations alone

The five Mathieu carriers are subgroups of symmetric groups on at
most twenty-four letters. The first Janko carrier is the group of
units of a submonoid of seven-by-seven matrices over the field with
eleven elements. These six bounds hold for any choice of generators.
-/

namespace GI.Simple.SmallBridge

variable {T : Type*} [Group T]

theorem mathieu {n : ℕ} (hn : n ≤ 24) {H : Subgroup (Equiv.Perm (Fin n))}
    (e : T ≃* H) : Nat.card T ≤ 2^248 := by
  rw [Nat.card_congr e.toEquiv]
  apply H.card_le_card_group.trans
  rw [Nat.card_perm,Nat.card_fin]
  exact (Nat.factorial_le hn).trans (by decide)

theorem matrix_units {p d : ℕ} [NeZero p]
    {H : Submonoid (Matrix (Fin d) (Fin d) (ZMod p))} (e : T ≃* Hˣ) :
    Nat.card T ≤ p^(d*d) := by
  let f : T → Matrix (Fin d) (Fin d) (ZMod p) := fun t => (e t).val.val
  have hi : Function.Injective f := fun _ _ h => e.injective (Units.ext (Subtype.ext h))
  apply (Nat.card_le_card_of_injective f hi).trans
  rw [← Nat.card_congr Matrix.of,Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_fin,pow_mul]

theorem janko_one {H : Submonoid (Matrix (Fin 7) (Fin 7) (ZMod 11))} (e : T ≃* Hˣ) :
    Nat.card T ≤ 2^248 :=
  (matrix_units e).trans (by decide)

end GI.Simple.SmallBridge
