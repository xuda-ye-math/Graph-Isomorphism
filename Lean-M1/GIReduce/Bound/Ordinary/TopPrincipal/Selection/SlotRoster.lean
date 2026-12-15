import GIReduce.Bound.Ordinary.TopPrincipal.Selection.PositionRoster
import GITheory.Group.Classification.Size

/-!
# Tracing the input and output sizes of the position list

The slot lists are the concatenated lists of the perfect steps.
For each fixed slot the initial letter scan has length at most d.
After discarding small atoms the total output length is logarithmic
in the dimension, independently of the initial alphabet sizes.
-/

namespace GI.Vector.Affine.Frame

open GI.Vector.Source.Atoms

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

theorem StepSelection.slotList {A : N.Advance K a R} {S : SlotFamily N} {b : ℕ}
    (s : StepSelection A S b) :
    ∃ xs : List S.I, (∀ x, x ∈ xs) ∧ xs.Nodup := by
  cases s with
  | abelian => exact ⟨[],fun i => Empty.elim i,.nil⟩
  | perfect u he hs h => exact ⟨u.w.points,u.w.complete,u.w.nodup⟩

variable {A : N.Packing K a R}

theorem SelectionTrace.slotList {S : SlotFamily N} {b : ℕ} (s : SelectionTrace A S b) :
    ∃ xs : List S.I, (∀ x, x ∈ xs) ∧ xs.Nodup := by
  induction s with
  | finish => exact ⟨[],fun i => Empty.elim i,.nil⟩
  | @prepend _ _ _ he hs L B S T b c t u ih =>
    obtain ⟨xs,hx,hn⟩ := t.slotList
    obtain ⟨ys,hy,hm⟩ := ih
    let l : List (S.I ⊕ T.I) := xs.map Sum.inl ++ ys.map Sum.inr
    refine ⟨l,?_,?_⟩
    · rintro (i|i)
      · exact List.mem_append_left _ (List.mem_map_of_mem (hx i))
      exact List.mem_append_right _ (List.mem_map_of_mem (hy i))
    apply List.nodup_append.mpr
    refine ⟨hn.map Sum.inl_injective,hm.map Sum.inr_injective,?_⟩
    intro x h y h' hxy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h'
    contradiction

theorem Selection.exists_slots (z : Selection A) :
    ∃ xs : List z.family.I, (∀ x, x ∈ xs) ∧ xs.Nodup ∧ xs.length ≤ A.slots := by
  classical
  obtain ⟨xs,hx,hn⟩ := z.trace.slotList
  exact ⟨xs,hx,hn,(List.toFinset_card_of_nodup hn).symm.le.trans
    ((Finset.card_le_univ _).trans z.slots)⟩

namespace Selection.AtomLabel

variable {z : Selection A} {H : Subgroup N.G} (D : z.AtomLabel H)

theorem letters_degree (i : z.family.I) (hi : D.C i) :
    Fintype.card (D.Ω i hi) ≤ d := by
  have hn := D.seven i hi
  rw [Nat.card_eq_fintype_card] at hn
  exact Simple.alt_degree_le ((by decide : 3 ≤ 7).trans hn)
    ((D.model i hi).trans (Fintype.equivFin _).altCongrHom) (z.embeds i)

theorem letter_input (ls : ∀ i : D.Big, List (D.lettersAt i)) (hs : ∀ i, (ls i).Nodup) :
    (∑ i, (ls i).length) ≤ Fintype.card D.Big * d := by
  have h (i : D.Big) : (ls i).length ≤ d := by
    classical
    exact (List.toFinset_card_of_nodup (hs i)).symm.le.trans
      ((Finset.card_le_univ _).trans (D.letters_degree _ _))
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

variable [DecidableEq z.family.I]

theorem positions_power (xs : List z.family.I) (hxs : ∀ x, x ∈ xs)
    (ls : ∀ i : D.Big, List (D.lettersAt i)) (hls : ∀ i x, x ∈ ls i)
    (hr : 2 ^ Fintype.card (Σ i, RetainedLetters (D.labels i)) ≤ N.dimension ^ 128) :
    2 ^ (D.positions xs ls).length ≤ N.dimension ^ 130 := by
  rw [D.positions_length xs hxs ls hls,pow_add]
  exact (Nat.mul_le_mul (z.count_subfamily D.smallSlot) hr).trans_eq (pow_add _ 2 128).symm

end Selection.AtomLabel
end GI.Vector.Affine.Frame
