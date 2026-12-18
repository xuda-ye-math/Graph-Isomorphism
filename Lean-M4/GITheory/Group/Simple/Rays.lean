import GITheory.Group.Simple.LineTests

/-!
# Lines from marked letters to fixed letters

The lift on s fixes every line joining one member of s to a fixed
letter, as long as one more mark is available in the nesting range.
If an outside point exists, lines from two distinct members of s
force a square lower bound on the number of outside letters.
-/

namespace GI.RightAction.Covers

variable {G X T : Type*} [Group G] [Group T] [Finite G] [Fintype X] [DecidableEq X]
    [IsSimpleGroup T] [Group.IsPerfect T] {ρ : RightAction G X} {p : G →* T}
    {k : ℕ} (h : ρ.Covers p (k+1)) (hd : ρ.Double) (hk : 3 ≤ k)
    {s : Finset X} {x y : X}

include h

theorem ray {a : X} (hs : s.card + 1 ≤ k) (ha : a ∈ s)
    (hy : y ∈ ρ.selected p s) : ρ.line p a y ⊆ ρ.selected p s := by
  have he := h.fixed_extend (by omega : s.card ≤ k+1) (Finset.subset_insert y _)
    (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (ρ.mem_selected p).mp hy
      · exact h.fixed_self (by omega) hz')
  have ht : ({a,y} : Finset X) ⊆ insert y s :=
    Finset.insert_subset (Finset.mem_insert_of_mem ha) (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self _ _))
  have hle := h.lift_anti ht ((Finset.card_insert_le _ _).trans hs)
  rw [he] at hle
  exact fun _ hz => (ρ.mem_selected p).mpr (hle.trans ((ρ.mem_selected p).mp hz))

include hd hk

theorem ray_outside {a : X} (hs : s.card + 1 ≤ k) (ha : a ∈ s)
    (hx : x ∉ ρ.selected p s) :
    (ρ.line p a x).erase a ⊆ (ρ.selected p s)ᶜ := by
  intro z hz
  obtain ⟨hza,hz'⟩ := Finset.mem_erase.mp hz
  have hax : a ≠ x := fun he => hx (h.self_selected (by omega) (he ▸ ha))
  apply Finset.mem_compl.mpr
  intro hfix
  have hline := h.ray hs ha hfix
  rw [h.exchange hd hk hax hza.symm hz'] at hline
  exact hx (hline (h.endpoints (by omega) hax).2)

theorem outside_square {a b : X} (hab : a ≠ b) (hs : s.card + 1 ≤ k) (ha : a ∈ s)
    (hb : b ∈ s) (hx : x ∉ ρ.selected p s) {m : ℕ}
    (hw : ∀ a b : X, a ≠ b → m+1 ≤ (ρ.line p a b).card) :
    (ρ.selected p s).card + m^2 ≤ Fintype.card X := by
  let Y := (ρ.line p a x).erase a
  let F := fun y => (ρ.line p b y).erase b
  have hx' (y : X) (hy : y ∈ Y) : y ∉ ρ.selected p s := Finset.mem_compl.mp
    (h.ray_outside hd hk hs ha hx hy)
  have hne (y : X) (hy : y ∈ Y) : b ≠ y :=
    fun he => hx' y hy (h.self_selected (by omega) (he ▸ hb))
  have hax : a ≠ x := fun he => hx (h.self_selected (by omega) (he ▸ ha))
  have hdis : (Y : Set X).PairwiseDisjoint F := by
    intro y hy z hz hyz
    apply Finset.disjoint_left.mpr
    intro w hwy hwz
    obtain ⟨hwb,hwy'⟩ := Finset.mem_erase.mp hwy
    have hwz' := (Finset.mem_erase.mp hwz).2
    have he : ρ.line p b y = ρ.line p b z :=
      (h.exchange hd hk (hne y hy) hwb.symm hwy').symm.trans
        (h.exchange hd hk (hne z hz) hwb.symm hwz')
    have hz' : z ∈ ρ.line p y b := by
      rw [line_swap,he]
      exact (h.endpoints (by omega) (hne z hz)).2
    have hby : b ∈ ρ.line p y z := by
      rw [h.exchange hd hk (hne y hy).symm hyz hz']
      exact (h.endpoints (by omega) (hne y hy).symm).2
    have hbl := h.closed_line hd hk hax y (Finset.mem_of_mem_erase hy)
      z (Finset.mem_of_mem_erase hz) hyz hby
    exact (Finset.mem_compl.mp (h.ray_outside hd hk hs ha hx
      (Finset.mem_erase.mpr ⟨hab.symm,hbl⟩))) (h.self_selected (by omega) hb)
  have hsub : Y.biUnion F ⊆ (ρ.selected p s)ᶜ :=
    Finset.biUnion_subset_iff_forall_subset.mpr (fun y hy =>
      h.ray_outside hd hk hs hb (hx' y hy))
  have hsize (y) (hy : y ∈ Y) : m ≤ (F y).card := by
    rw [show F y = _ from rfl, Finset.card_erase_of_mem (h.endpoints (by omega) (hne y hy)).1]
    have := hw b y (hne y hy)
    omega
  have hY : m ≤ Y.card := by
    rw [show Y = _ from rfl, Finset.card_erase_of_mem (h.endpoints (by omega) hax).1]
    have := hw a x hax
    omega
  have hsum := Finset.card_nsmul_le_sum Y (fun y => (F y).card) m hsize
  rw [smul_eq_mul,← Finset.card_biUnion hdis] at hsum
  have hle := (Nat.mul_le_mul_right m hY).trans (hsum.trans (Finset.card_le_card hsub))
  rw [Finset.card_compl] at hle
  have := (ρ.selected p s).card_le_univ
  rw [pow_two]
  omega

end GI.RightAction.Covers
