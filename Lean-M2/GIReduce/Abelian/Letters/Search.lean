import GITheory.Abelian.Letters.Blocks

/-!
# A single pass through the reversible blocks

Keep the running operator instead of recomputing products. Each fresh
position costs one difference product and one zero test. A discarded
block stays discarded because the differences commute.
-/

namespace GI.Abelian.Letters.Blocks

variable {J R : Type*} [Ring R] (B : Blocks J R)

structure Scan (J R : Type*) where
  kept : Finset J
  value : R
  visits : ℕ

def Good (p : Scan J R) := p.value = B.op p.kept ∧ p.value ≠ 0

def Covered (p : Scan J R) (i : J) := i ∉ p.kept → B.diff i * p.value = 0

variable [DecidableEq J] [DecidableEq R]

def step (p : Scan J R) (i : J) : Scan J R :=
  if i ∈ p.kept then p else
    let x := B.diff i * p.value
    if x = 0 then {p with visits := p.visits+1}
    else ⟨insert i p.kept,x,p.visits+1⟩

theorem step_good {p : Scan J R} (h : B.Good p) (i : J) : B.Good (B.step p i) := by
  unfold step
  split
  · exact h
  · rename_i hi
    dsimp only
    split
    · exact h
    · rename_i hn
      exact ⟨by dsimp only; rw [B.op_insert _ _ hi,h.1],hn⟩

theorem step_covered (p : Scan J R) (i j : J) (h : i = j ∨ B.Covered p j) :
    B.Covered (B.step p i) j := by
  unfold step
  split
  · rename_i hi
    exact h.elim (fun e hh => False.elim (hh (e ▸ hi))) id
  dsimp only
  split
  · rename_i hx
    exact h.elim (fun e _ => e ▸ hx) id
  intro hj
  have hji : j ≠ i ∧ j ∉ p.kept := not_or.mp (mt Finset.mem_insert.mpr hj)
  dsimp only
  rw [← mul_assoc,(B.pairwise_diff j i).eq,mul_assoc,
    (h.resolve_left (Ne.symm hji.1)) hji.2,mul_zero]

theorem step_visits (p : Scan J R) (i : J) : (B.step p i).visits ≤ p.visits+1 := by
  simp only [step]
  split
  · omega
  split <;> exact le_rfl

def search (xs : List J) : Scan J R := xs.foldl B.step ⟨∅,1,0⟩

theorem fold_spec (xs : List J) (p : Scan J R) (hp : B.Good p) :
    let z := xs.foldl B.step p
    B.Good z ∧ (∀ i, i ∈ xs ∨ B.Covered p i → B.Covered z i) ∧
      z.visits ≤ p.visits+xs.length := by
  induction xs generalizing p with
  | nil => exact ⟨hp,fun i hi => hi.resolve_left (List.not_mem_nil),le_rfl⟩
  | cons x xs ih =>
    obtain ⟨hg,he,hl⟩ := ih _ (B.step_good hp x)
    refine ⟨hg,?_,?_⟩
    · intro i hi
      apply he
      rcases hi with (hi|hi)
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact Or.inr (B.step_covered _ _ _ (.inl rfl))
        · exact Or.inl hi
      · exact Or.inr (B.step_covered _ _ _ (.inr hi))
    · dsimp only [List.foldl_cons,List.length_cons]
      have hx := B.step_visits p x
      omega

theorem search_spec [Nontrivial R] (xs : List J) (hx : ∀ i, i ∈ xs) :
    B.Maximal (B.search xs).kept ∧ (B.search xs).value = B.op (B.search xs).kept ∧
      (B.search xs).visits ≤ xs.length := by
  obtain ⟨hg,hc,hl⟩ := B.fold_spec xs ⟨∅,1,0⟩ ⟨B.op_empty.symm,one_ne_zero⟩
  refine ⟨⟨?_,?_⟩,hg.1,?_⟩
  · rw [search,← hg.1]; exact hg.2
  · intro i hi
    rw [search,← hg.1]
    exact hc i (.inl (hx i)) hi
  · simpa only [search,zero_add] using hl

end GI.Abelian.Letters.Blocks
