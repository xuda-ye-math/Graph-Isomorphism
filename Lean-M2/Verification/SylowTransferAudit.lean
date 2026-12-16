import GITheory.Group.Height.Outer.Orthogonal.Sylow.Transfer
import GITheory.Group.Height.Outer.Orthogonal.Sylow.Index

/-!
# Verification of Sylow transfer and the index bound

The first test specifies both transported subgroups element by element.
The second combines transfer with the counting argument. Its input is
a collision among any four eligible subgroups in the cover. Its output
counts actual cosets and lifts the conjugating element back to the cover.
-/

namespace GI.Verification.SylowTransferAudit

open GI.Height.OuterBudget.Quad.Sylows

variable {G T : Type*} [Group G] [Group T] {p : ℕ} (q : G →* T)

private theorem image_iff (H : Subgroup G) (a : MulAut T) (t : T) :
    t ∈ (H.map q).map a.toMonoidHom ↔ ∃ x ∈ H, a (q x) = t := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,he⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,⟨x,hx,rfl⟩,he⟩

theorem membership (hq : Function.Surjective q)
    (hk : ∀ x : G, q x = 1 → ∀ y : G, y*x = x*y)
    (S : Sylow p G) (P H : Subgroup G) (hP : S.toSubgroup ≤ P) (hH : H ≤ S.toSubgroup)
    (hn : ∀ g ∈ P, ∀ x ∈ H, g*x*g⁻¹ ∈ H)
    (hm : ∀ M : Subgroup G, IsPGroup p M →
      (∀ g ∈ P, ∀ x ∈ M, g*x*g⁻¹ ∈ M) → M ≤ H)
    (a : MulAut T)
    (ha : ∀ t : T, (∃ s ∈ S, a (q s) = t) ↔ ∃ s ∈ S, q s = t) :
    ∃ P' A : Subgroup G,
      (∀ x : G, x ∈ P' ↔ ∃ y ∈ P, a (q y) = q x) ∧
      (∀ x : G, x ∈ A ↔ x ∈ S ∧ ∃ y ∈ H, a (q y) = q x) ∧
      S.toSubgroup ≤ P' ∧ A ≤ S.toSubgroup ∧
      (∀ g ∈ P', ∀ x ∈ A, g*x*g⁻¹ ∈ A) ∧
      (∀ M : Subgroup G, IsPGroup p M →
        (∀ g ∈ P', ∀ x ∈ M, g*x*g⁻¹ ∈ M) → M ≤ A) ∧
      ∀ t : T, (∃ x ∈ A, q x = t) ↔ ∃ x ∈ H, a (q x) = t := by
  have hker : q.ker ≤ Subgroup.center G :=
    fun x hx => Subgroup.mem_center_iff.mpr (hk x hx)
  have hs : (S.toSubgroup.map q).map a.toMonoidHom = S.toSubgroup.map q :=
    Subgroup.ext fun t => (image_iff q S.toSubgroup a t).trans (ha t)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := transfer_explicit q hq hker S hP hH
    (Subgroup.le_normalizer_iff.mpr hn)
    (fun M hp h => hm M hp (Subgroup.le_normalizer_iff.mp h)) a hs
  refine ⟨_,_,fun x => image_iff q P a (q x),?_,h₁,h₂,
    Subgroup.le_normalizer_iff.mp h₃,fun M hp h => h₄ M hp (Subgroup.le_normalizer_iff.mpr h),?_⟩
  · intro x
    exact and_comm.trans (and_congr_right fun _ => image_iff q H a (q x))
  · intro t
    exact (iff_of_eq (congrArg (fun K : Subgroup T => t ∈ K) h₅)).trans (image_iff q H a t)

theorem count [Finite G] [Fact p.Prime] (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center G) (S : Sylow p G) (P H : Subgroup G)
    (hP : S.toSubgroup ≤ P) (hH : H ≤ S.toSubgroup)
    (hn : P ≤ Subgroup.normalizer H)
    (hm : ∀ M : Subgroup G, IsPGroup p M → P ≤ Subgroup.normalizer M → M ≤ H)
    (collision : ∀ B A : Fin 4 → Subgroup G,
      (∀ i, S.toSubgroup ≤ B i ∧ A i ≤ S.toSubgroup ∧
        (∀ g ∈ B i, ∀ x ∈ A i, g*x*g⁻¹ ∈ A i) ∧
        (∀ M : Subgroup G, IsPGroup p M →
          (∀ g ∈ B i, ∀ x ∈ M, g*x*g⁻¹ ∈ M) → M ≤ A i)) →
      ∃ i j, i ≠ j ∧ A i = A j) :
    ∃ U : Subgroup (MulAut T), Nat.card (MulAut T ⧸ U) ≤ 3 ∧
      ∀ a ∈ U, ∃ g : G, ∀ t : T,
        (∃ x ∈ H, a (q x) = t) ↔ ∃ x ∈ H, q g * q x * (q g)⁻¹ = t := by
  have h : ∀ f : Fin 4 → MulAut T,
      (∀ i, (S.toSubgroup.map q).map (f i).toMonoidHom = S.toSubgroup.map q) →
      ¬ Function.Injective (fun i => (H.map q).map (f i).toMonoidHom) := by
    intro f hf hi
    choose B A hB hA hN hM he using fun i =>
      transfer q hq hk S hP hH hn hm (f i) (hf i)
    obtain ⟨i,j,hij,heq⟩ := collision B A (fun i =>
      ⟨hB i,hA i,Subgroup.le_normalizer_iff.mp (hN i),
        fun M hp h => hM i M hp (Subgroup.le_normalizer_iff.mpr h)⟩)
    exact hij (hi ((he i).symm.trans ((congrArg (Subgroup.map q) heq).trans (he j))))
  obtain ⟨U,hu,ha⟩ := index_three_map q hq S (H.map q) h
  refine ⟨U,hu,?_⟩
  intro a hU
  obtain ⟨s,hs⟩ := ha a hU
  obtain ⟨g,rfl⟩ := hq s
  refine ⟨g,fun t => ?_⟩
  rw [← image_iff q H a t,hs]
  exact image_iff q H (MulAut.conj (q g)) t

#print axioms transfer_explicit
#print axioms transfer
#print axioms index_bound
#print axioms index_three
#print axioms index_three_map
#print axioms membership
#print axioms count

end GI.Verification.SylowTransferAudit
