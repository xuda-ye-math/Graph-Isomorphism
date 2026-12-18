import GITheory.Group.Classification.Bridge.Small.Ambient

/-!
# Independent checks of the elementary catalog alternatives

The last two orders are supplied as their prime factorizations. The
arithmetic statement is independent of all group-model assumptions.
The carrier transfer separately exposes the order evidence it needs.
-/

namespace GI.Verify.SmallBridge

open GI.Simple GI.Simple.SmallBridge

variable {T : Type*} [Group T]

theorem cyclic [Nontrivial T] [Group.IsPerfect T] {p : ℕ} (hp : p.Prime)
    (e : T ≃* Multiplicative (ZMod p)) : False :=
  no_cyclic (T := T) ⟨p,hp,⟨e⟩⟩

theorem alternating_case {n : ℕ} (hn : 5 ≤ n) (e : T ≃* alternatingGroup (Fin n)) :
    (∃ m : ℕ, 7 ≤ m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨ Nat.card T ≤ 360 :=
  alternating ⟨n,hn,⟨e⟩⟩

theorem elementary [IsSimpleGroup T] [Group.IsPerfect T] {P : Prop}
    (h : (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨ P)
    (hp : P → ClassicalFamily T ∨ ExceptionalModel T) :
    NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T :=
  dispatch h (fun h' => Or.inr (hp h'))

theorem numerical (n : ℕ)
    (hn : n ∈ ([7920, 95040, 443520, 10200960,
        244823040, 175560, 604800, 50232960,
        86775571046077562880, 4157776806543360000, 42305421312000, 495766656000,
        64561751654400, 4089470473293004800, 1255205709190661721292800, 44352000,
        898128000, 4030387200, 145926144000, 448345497600,
        460815505920, 273030912000000, 51765179004000000, 90745943887872000,
        2^41 * 3^13 * 5^6 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,
        2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71] : List ℕ)) :
    n < 2^180 ∧ n ≤ 2^248 := by
  have h : n ∈ orders := hn
  exact ⟨order_lt h,order_le h⟩

theorem transfer {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)]
    (hc : ∀ i, Nat.card (C i) ∈ orders) (h : ∃ i, Nonempty (T ≃* C i)) :
    Nat.card T ≤ 2^248 :=
  indexed_small C hc h

theorem permutation_carriers {n : ℕ} (hn : n = 11 ∨ n = 12 ∨ n = 22 ∨ n = 23 ∨ n = 24)
    (x y : Equiv.Perm (Fin n)) (e : T ≃* Subgroup.closure {x,y}) : Nat.card T ≤ 2^248 :=
  mathieu (by omega) e

theorem first_janko (x y : Matrix (Fin 7) (Fin 7) (ZMod 11))
    (e : T ≃* (Submonoid.closure {x,y})ˣ) : Nat.card T ≤ 2^248 :=
  janko_one e

#print axioms permutation_carriers
#print axioms first_janko
#print axioms cyclic
#print axioms alternating_case
#print axioms elementary
#print axioms numerical
#print axioms transfer
#print axioms orders_length
#print axioms orders_distinct
#print axioms baby_value
#print axioms monster_value
#print axioms ExplicitClassification.of_remaining

end GI.Verify.SmallBridge
