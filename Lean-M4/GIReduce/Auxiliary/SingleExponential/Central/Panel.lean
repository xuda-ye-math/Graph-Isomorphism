import GITheory.Auxiliary.SingleExponential.Central.Atlas
import GIReduce.Position.Batches.Transversal

/-!
# Ordered cosets at a cut

The same capped traversal tests admissibility and supplies the cosets.
Each block begins with the identity. Concatenating the blocks at all
reachable cuts gives the numerical order of the atlas.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Sift GI.Position.Batches
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {K : Subgroup (Perm X)}

abbrev bound (X : Type) [Fintype X] := 2 ^ (484 * Fintype.card X)

abbrev sectionGroup (K : Subgroup (Perm X)) (A : Finset X) := (group K A).subgroupOf K

variable (l : List K) (top : listGroup l = ⊤) (A : Finset X)

def panel : List K := stages (cosets (sectionGroup K A)) (QuotientGroup.mk 1) l (bound X)

theorem fits (h : Good K A) : (panel l A).length ≤ bound X := by
  let _ := Fintype.ofFinite (K ⧸ sectionGroup K A)
  change (sectionGroup K A).index ≤ bound X at h
  rw [panel,← reached_card]
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at h
  exact (Finset.card_le_univ _).trans h

include top in
theorem covered (h : (panel l A).length ≤ bound X) (k : K) :
    ∃ r ∈ panel l A, (cosets (sectionGroup K A)).act (QuotientGroup.mk 1) r =
      (cosets (sectionGroup K A)).act (QuotientGroup.mk 1) k := by
  rw [panel,← reached_card] at h
  apply (mem_reached _ _ _).mp
  by_contra miss
  exact h.not_gt (strict_growth _ _ _ (top.symm ▸ Subgroup.mem_top k) _ miss)

include top in
theorem admissible : (panel l A).length ≤ bound X ↔ Good K A := by
  refine ⟨fun h => ?_,fits l A⟩
  let _ := Fintype.ofFinite (K ⧸ sectionGroup K A)
  have full : reached (cosets (sectionGroup K A)) (QuotientGroup.mk 1) l (bound X) =
      Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective a
    have hv := (mem_reached _ _ _).mpr (covered l top A h k⁻¹)
    rwa [cosets_apply,inv_inv] at hv
  change (sectionGroup K A).index ≤ bound X
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card,← Finset.card_univ,← full,reached_card]
  exact h

theorem unique {r s : K} (hr : r ∈ panel l A) (hs : s ∈ panel l A)
    (h : (cosets (sectionGroup K A)).act (QuotientGroup.mk 1) r =
      (cosets (sectionGroup K A)).act (QuotientGroup.mk 1) s) : r = s :=
  List.inj_on_of_nodup_map (stages_nodup _ _ _ _) hr hs h

variable (cuts : List (Finset X)) (nd : cuts.Nodup) (hc : ∀ B, B ∈ cuts ↔ Reach K B)

def entries := cuts.flatMap fun B => (panel l B).map (Prod.mk B)

theorem listed (a : Finset X × K) :
    a ∈ entries l cuts ↔ a.1 ∈ cuts ∧ a.2 ∈ panel l a.1 := by
  rcases a with ⟨B,k⟩
  simp [entries]

include nd in
theorem distinct : (entries l cuts).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun B _ => ?_,nd.imp ?_⟩
  · apply List.Nodup.map (fun _ _ e => congrArg Prod.snd e)
    exact List.Nodup.of_map _ (stages_nodup _ _ _ _)
  intro B D ne a hb hd
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨d,_,he⟩ := List.mem_map.mp hd
  exact ne (congrArg Prod.fst he.symm)

include nd hc top in
def atlas : Atlas K where
  J := Fin (entries l cuts).length
  part j := ((entries l cuts).get j).1
  r j := ((entries l cuts).get j).2
  reachable j := (hc _).mp ((listed _ _ _).mp (List.get_mem _ j)).1
  normalized j he := by
    have hr := ((listed l cuts _).mp (List.get_mem _ j)).2
    apply unique _ _ hr (stages_one _ _ _ _)
    rw [cosets_iff]
    change _ ∈ (group K _).subgroupOf K
    rw [he,at_empty]
    exact Subtype.property _
  locate B h k := by
    obtain ⟨b,hb,he⟩ := covered l top B (fits l B h.good) k
    obtain ⟨j,hj⟩ := List.get_of_mem ((listed l cuts (B,b)).mpr ⟨(hc _).mpr h,hb⟩)
    refine ⟨j,?_,?_⟩
    · dsimp only
      rw [hj]
      exact ⟨rfl,(cosets_iff (sectionGroup K B) k b).mp he.symm⟩
    rintro i ⟨hi,ht⟩
    have hr := ((listed l cuts _).mp (List.get_mem _ i)).2
    rw [hi] at hr
    have hu := unique l B hr hb (((cosets_iff (sectionGroup K B) k _).mpr ht).symm.trans he.symm)
    exact (distinct l cuts nd).get_inj_iff.mp ((Prod.ext hi hu).trans hj.symm)

end GI.Auxiliary.SingleExponential.Central.Cut
