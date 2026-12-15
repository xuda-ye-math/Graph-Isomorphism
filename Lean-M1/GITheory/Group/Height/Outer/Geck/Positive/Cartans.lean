import GITheory.Group.Geck.Types

/-!
# Simple orbits of the twisted exceptional diagrams

The Cartan matrix determines the degree of each vertex. In both diagrams
adjacent vertices have distinct degrees. In E₆ the degree and adjacency
to the branch vertex have fibers of size at most two. In D₄ the branch
vertex is fixed and only a permutation of its three leaves remains.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {r : ℕ}

private theorem degree_invariant (A : Matrix (Fin r) (Fin r) ℤ) (σ : Equiv.Perm (Fin r))
    (h : ∀ i j, A (σ i) (σ j) = A i j) (i : Fin r) :
    degree A (σ i) = degree A i := by
  unfold degree
  rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp σ]
  simp only [ne_eq, σ.injective.eq_iff, h]

private theorem d4_order (σ : Equiv.Perm (Fin 4)) (h : σ 2 = 2) :
    (∀ i, σ (σ i) = i) ∨ (∀ i, σ (σ (σ i)) = i) := by
  have aux : ∀ a b c : Fin 4, a ≠ 2 → b ≠ 2 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      let f : Fin 4 → Fin 4 := ![a, b, 2, c]
      (∀ i, f (f i) = i) ∨ (∀ i, f (f (f i)) = i) := by decide +kernel
  have he : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, 2, σ 3] := by
    funext i
    fin_cases i <;> simp [h]
  have hp (i : Fin 4) (hi : i ≠ 2) : σ i ≠ 2 := by
    rw [← h]
    exact σ.injective.ne hi
  rw [he]
  exact aux _ _ _ (hp 0 (by decide)) (hp 1 (by decide)) (hp 3 (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

private theorem e6_order (σ : Equiv.Perm (Fin 6))
    (h : ∀ i j, CartanMatrix.E 6 (σ i) (σ j) = CartanMatrix.E 6 i j) :
    ∀ i, σ (σ i) = i := by
  let A := CartanMatrix.E 6
  have hd := degree_invariant A σ h
  have hu : ∀ i, degree A i = 3 ↔ i = 3 := by decide +kernel
  have hs : σ 3 = 3 := (hu _).mp ((hd 3).trans ((hu 3).mpr rfl))
  have hf (i) : A (σ i) 3 = A i 3 := (congrArg (A (σ i)) hs.symm).trans (h i 3)
  have aux : ∀ i j k, degree A j = degree A i → degree A k = degree A j →
      A j 3 = A i 3 → A k 3 = A j 3 → j = i ∨ k = j ∨ k = i := by decide +kernel
  intro i
  rcases aux i (σ i) (σ (σ i)) (hd _) (hd _) (hf _) (hf _) with he | he | he
  · rw [he, he]
  · exact he.trans (σ.injective he)
  · exact he

private theorem base_transfer {A : Matrix (Fin r) (Fin r) ℤ} (h : HasCartan b A)
    (D : Diagram b) (hd : ∀ i j, degree A j = degree A i → j ≠ i → A i j = 0)
    (ho : ∀ σ : Equiv.Perm (Fin r), (∀ i j, A (σ i) (σ j) = A i j) →
      (∀ i, σ (σ i) = i) ∨ (∀ i, σ (σ (σ i)) = i)) :
    (∀ i : b.support, D.base i ≠ i → P.pairing i (D.base i) = 0) ∧
      ((∀ i, D.base (D.base i) = i) ∨ (∀ i, D.base (D.base (D.base i)) = i)) := by
  obtain ⟨s, hs⟩ := h
  let σ := (s.trans D.base).trans s.symm
  have he (i) : s (σ i) = D.base (s i) := s.apply_symm_apply _
  have hc (i j) : A (σ i) (σ j) = A i j := by
    rw [← hs, he, he, D.cartan, hs]
  constructor
  · intro i hi
    obtain ⟨i, rfl⟩ := s.surjective i
    rw [← cartan_pairing, ← he, hs]
    exact hd i (σ i) (degree_invariant A σ hc i)
      (fun hi' => hi ((he i).symm.trans (congrArg s hi')))
  · rcases ho σ hc with h2 | h3
    · left
      intro i
      obtain ⟨i, rfl⟩ := s.surjective i
      rw [← he, ← he, h2]
    · right
      intro i
      obtain ⟨i, rfl⟩ := s.surjective i
      rw [← he, ← he, ← he, h3]

theorem twisted_base_data {e : ℕ} (h : TwistedType b e) (D : Diagram b) :
    (∀ i : b.support, D.base i ≠ i → P.pairing i (D.base i) = 0) ∧
      ((∀ i, D.base (D.base i) = i) ∨ (∀ i, D.base (D.base (D.base i)) = i)) := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · refine base_transfer h D ?_ (fun σ hs => d4_order σ ?_)
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have hu : ∀ i, degree (CartanMatrix.D 4) i = 3 ↔ i = 2 := by decide +kernel
    exact (hu _).mp ((degree_invariant _ σ hs 2).trans ((hu 2).mpr rfl))
  · refine base_transfer h D ?_ fun σ hs => Or.inl (e6_order σ hs)
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

end GI.Geck.Bruhat
