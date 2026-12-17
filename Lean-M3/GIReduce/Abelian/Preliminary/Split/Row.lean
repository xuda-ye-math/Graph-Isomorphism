import GIReduce.Abelian.Preliminary.Cover.Solve

/-!
# A permutation presentation of a containing block image

The sender has a list of generators for the old top kernel D. A row
gives a permutation presentation of J together with a choice of lift
in that presentation for the image of each generator of D. This choice
need not preserve multiplication or be faithful on D.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Service GI.Faithful Subgroup

structure Row (D : Type) where
  H : Type
  group : Group H
  dec : DecidableEq H
  degree : ℕ
  view : Domain H (Fin degree)
  generators : List H
  full : listGroup generators = ⊤
  denominator : List H
  lift : D → H

attribute [instance] Row.group Row.dec

namespace Row

variable {D : Type} [Group D] (r : Row D) (s : List D)
    {J : Type} [Group J] (R : Subgroup J) (p : D →* R)

structure Valid (q : r.H →* J) : Prop where
  onto : Function.Surjective q
  kernel : listGroup r.denominator = q.ker
  lifts : ∀ x ∈ s, q (r.lift x) = (p x).val

def tested := Heavy.Compute.lists r.view r.generators r.full r.denominator

def large := r.tested.getD []

def center := Heavy.Compute.centerList r.view r.generators r.full r.denominator

def centralizer := Heavy.Compute.centralizerList r.view r.generators r.full r.denominator

def actual := s.map r.lift ++ r.denominator

def selected := r.tested.isSome && r.large.all (r.view.member (r.actual s))

variable {r s R p} {q : r.H →* J} (h : r.Valid s R p q)
include h

theorem Valid.actual_eq (hs : listGroup s = ⊤) (hp : Function.Surjective p) :
    listGroup (r.actual s) = R.comap q := by
  have he : (s.map r.lift).map q = s.map (R.subtype.comp p) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => h.lifts x hx)
  have hm : (listGroup (s.map r.lift)).map q = R := by
    rw [← listGroup_map,he,listGroup_map,hs,← map_map,map_top_of_surjective p hp,Subgroup.map_top,subtype_range]
  rw [actual,listGroup_append,h.kernel,← comap_map_eq,hm]

variable [Finite J] {E : Subgroup J} [E.Normal] (ha : Heavy.Accept E)

theorem Valid.accepted (hsel : r.selected s = true)
    (hs : listGroup s = ⊤) (hp : Function.Surjective p) :
    ∃ E : Subgroup J, ∃ _ : E.Characteristic, Heavy.Accept E ∧ E ≤ R := by
  obtain ⟨someList,inside⟩ := Bool.and_eq_true_iff.mp hsel
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp someList
  obtain ⟨E,_,hE,_,he⟩ := Heavy.Compute.lists_some r.view r.generators r.full _
    h.onto h.kernel hl
  refine ⟨E,inferInstance,hE,?_⟩
  rw [← he,map_le_iff_le_comap,← h.actual_eq hs hp]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  apply (r.view.member_iff _ _).mp
  exact List.all_eq_true.mp inside x (by rw [large,hl]; exact hx)

include ha

theorem Valid.large_eq : listGroup r.large = E.comap q := by
  obtain ⟨l,hl,he⟩ := (Heavy.Compute.lists_correct r.view r.generators r.full _
    h.onto h.kernel E).mp ha
  rw [large,tested,hl]
  exact he

theorem Valid.selected (hs : listGroup s = ⊤) (hp : Function.Surjective p) (hle : E ≤ R) :
    r.selected s = true := by
  obtain ⟨l,hl,_⟩ := (Heavy.Compute.lists_correct r.view r.generators r.full _
    h.onto h.kernel E).mp ha
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Option.isSome_iff_exists.mpr ⟨l,hl⟩,List.all_eq_true.mpr ?_⟩
  intro x hx
  apply (r.view.member_iff _ _).mpr
  rw [h.actual_eq hs hp]
  exact comap_mono hle ((h.large_eq ha).le (subset_closure hx))

theorem Valid.center_eq :
    listGroup r.center = ((Subgroup.center E).map E.subtype).comap q :=
  Heavy.Compute.centerList_correct _ _ _ _ h.onto h.kernel ha

theorem Valid.centralizer_eq :
    listGroup r.centralizer = (Subgroup.centralizer (E : Set J)).comap q :=
  Heavy.Compute.centralizerList_correct _ _ _ _ h.onto h.kernel ha

end Row
end GI.Abelian.Preliminary.Split
