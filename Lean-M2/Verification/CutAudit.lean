import GIReduce.Bound.Cut.Blocks.Price

/-!
# Structural cut regression

Translate the quotient kernel back to the usual left permutation
action. Verify the same small group on two points and again with two
fixed points, which changes the cutoff so its orbit stays intact.
-/

namespace GI.CutAudit

open GI.Service GI.Faithful Equiv

theorem blocks {d n : ℕ} (hn : 1 < n) (G : Subgroup (Perm (Fin n))) (hG : GammaHat d G)
    (s : List G) (hs : listGroup s = ⊤) :
    ∃ (m : ℕ) (c : Fin n → Fin m) (K : Subgroup G) (_ : K.Normal) (t : List G),
      Function.Surjective c ∧ m ≤ n ∧
      (∀ i j, c i = c j → ∀ g : G, c (g.val i) = c (g.val j)) ∧
      (∀ a, (Nat.card {i // c i = a})^2 ≤ n) ∧
      (∀ g : G, g ∈ K ↔ ∀ i, c (g.val i) = c i) ∧ listGroup t = K ∧
      t.length ≤ n^2 ∧
      (Nat.clog 2 (Nat.card (G ⧸ K)) + 1)^2 ≤
        n * ((Scales.mk d).P^6 * (Nat.clog 2 (n+2)+1)^3)^2 := by
  let D : Domain G (Fin n) := ⟨RightAction.ofPerm G.subtype,
    by rw [RightAction.toPerm_ofPerm]; exact G.subtype_injective,
    List.finRange _,List.mem_finRange,List.nodup_finRange _⟩
  let P := D.terminal s hs
  refine ⟨_,P.cell,P.K,inferInstance,P.kernel s,P.onto,by simpa using P.length_le,
    ?_,?_,?_,P.kernel_eq s hs,by simpa using P.kernel_length s,?_⟩
  · intro i j hij g
    apply (P.cell_eq _ _).mpr
    have he := P.invariant ((P.cell_eq _ _).mp hij) g⁻¹
    change P.r ((g.val⁻¹)⁻¹ i) ((g.val⁻¹)⁻¹ j) at he
    simpa using he
  · intro a
    obtain ⟨x,rfl⟩ := P.onto a
    rw [P.fiber_card]
    simpa using D.terminal_small s hs x
  · intro g
    rw [← P.K.inv_mem_iff,Partition.K,Partition.action,RightAction.block_kernel P.invariant]
    apply forall_congr'
    intro i
    change P.r ((g.val⁻¹)⁻¹ i) i ↔ _
    rw [inv_inv,P.cell_eq]
  exact cut_budget (d := d) hn (by simpa using D.terminal_log s hs hG)

abbrev H := Perm (Fin 2)
def s : List H := [swap 0 1]

theorem generated : listGroup s = ⊤ := by
  have ht : Nontrivial (listGroup s) := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    have hm : swap 0 1 ∈ listGroup s := Subgroup.mem_closure_of_mem (show _ ∈ s by simp [s])
    intro he
    rw [he,Subgroup.mem_bot] at hm
    have h := congrArg (fun g : H => g 0) hm
    simp at h
  apply Subgroup.eq_top_of_card_eq
  refine le_antisymm (Subgroup.card_le_card_group _) ?_
  rw [Nat.card_perm,Nat.card_fin]
  exact Finite.one_lt_card

def two : Domain H (Fin 2) :=
  ⟨RightAction.ofPerm (MonoidHom.id _),by rw [RightAction.toPerm_ofPerm]; exact Function.injective_id,
    List.finRange _,List.mem_finRange,List.nodup_finRange _⟩

example : (two.terminal s generated).points.length = 2 := by decide +kernel

theorem rigid {G : Type} [Group G] {n : ℕ} {D : Domain G (Fin n)} (P : Partition D)
    (he : P.points.length = n) : P.K = ⊥ := by
  have hi := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨P.onto,by rw [Nat.card_fin,Nat.card_fin,he]⟩
  apply bot_unique
  rw [← D.ρ.toPerm.ker_eq_bot D.faithful]
  intro g hg
  apply (D.ρ.ker_iff_fixed g).mpr
  intro x
  have h := (RightAction.block_kernel P.invariant g).mp hg x
  exact hi.1 ((P.cell_eq _ _).mpr h)

example : (two.terminal s generated).K = ⊥ := rigid _ (by decide +kernel)

def four : Domain H (Fin 2 ⊕ Fin 2) where
  ρ := two.ρ.sum (RightAction.ofPerm (1 : H →* Perm (Fin 2)))
  faithful := by
    intro g h e
    apply two.faithful
    apply Equiv.Perm.ext; intro x
    exact Sum.inl.inj (congrArg (fun p : Perm (Fin 2 ⊕ Fin 2) => p (.inl x)) e)
  points := [.inl 0,.inl 1,.inr 0,.inr 1]
  nodup := by decide
  covers := by
    rintro (x|x) <;> fin_cases x <;> simp

example : (four.forest s generated 0).points.length = 3 := by decide +kernel

theorem unchanged {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (h : (Nat.card G)^2 ≤ Fintype.card X) (k : ℕ) :
    (D.forest s hs k).r = D.ρ.orbitPartition ⊤ := by
  induction k with
  | zero => exact D.forest_zero s hs
  | succ k ih =>
    let P := D.forest s hs k
    apply le_antisymm (D.forest_orbits s hs _)
    rw [← ih]
    intro y x hy
    apply (D.forest_step s hs k).small _ hy
    let f : G → P.Block x := fun g => ⟨D.ρ.act x g,by
      rw [show P.r = _ from ih]
      exact ⟨g⁻¹,Subgroup.mem_top _,D.ρ.act_inv x g⟩⟩
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨g,_,hg⟩ := D.forest_orbits s hs k (P.r.symm z.property)
      exact ⟨g,Subtype.ext hg⟩
    have he : P.width x ≤ Nat.card G := by
      rw [Partition.width,← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective f hf
    exact ((Nat.pow_le_pow_left he 2).trans h).not_gt

theorem all_fixed {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (h : (Nat.card G)^2 ≤ Fintype.card X) : (D.terminal s hs).K = ⊤ := by
  apply top_unique
  intro g _
  apply (RightAction.block_kernel (D.terminal s hs).invariant _).mpr
  rw [Domain.terminal,unchanged D s hs h]
  exact fun x => ⟨g⁻¹,Subgroup.mem_top _,D.ρ.act_inv x g⟩

example : (four.terminal s generated).K = ⊤ :=
  all_fixed four s generated (by rw [Nat.card_perm,Nat.card_fin,Fintype.card_sum]; decide)

#print axioms blocks
#print axioms terminal
#print axioms terminalUnits_bound

end GI.CutAudit
