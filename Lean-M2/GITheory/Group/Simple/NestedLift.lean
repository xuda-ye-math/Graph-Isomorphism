import GITheory.Group.Simple.Puncture

/-!
# Compatibility of stabilizer lifts under point deletion

Successive restrictions to subgroups do not change the canonical
lift in the ambient group. Thus the fixed letters on the punctured
domain are the fixed letters of the combined test outside the already
deleted set.
-/

namespace GI

variable {G X T : Type*} [Group G] [Group T]

theorem Simple.coreLift.subtype [Finite G] [Group.IsPerfect T] (p : G →* T)
    (A : Subgroup G) (B : Subgroup A) (hb : B.map (p.comp A.subtype) = ⊤) :
    (coreLift (p.comp A.subtype) B).map A.subtype = coreLift p (B.map A.subtype) := by
  have ho : (B.map A.subtype).map p = ⊤ := by rw [Subgroup.map_map,hb]
  obtain ⟨hle,hn,hfull⟩ := spec ho
  obtain ⟨hle',hn',hfull'⟩ := spec hb
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply le_of_full
    · exact (Subgroup.comap_mono (f := A.subtype) hle).trans
        (Subgroup.comap_map_eq_self_of_injective A.subtype_injective B).le
    · apply Subgroup.le_normalizer_iff.mpr
      intro g hg x hx
      exact Subgroup.le_normalizer_iff.mp hn _ (Subgroup.mem_map_of_mem A.subtype hg) _ hx
    · rw [← Subgroup.map_map, Subgroup.map_comap_eq,A.subtype_range,
        inf_eq_right.mpr (hle.trans (Subgroup.map_subtype_le _)),hfull]
  · apply le_of_full (Subgroup.map_mono hle')
    · apply Subgroup.le_normalizer_iff.mpr
      rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
      exact ⟨_,Subgroup.le_normalizer_iff.mp hn' g hg x hx,rfl⟩
    · rw [Subgroup.map_map,hfull']

namespace RightAction

variable (ρ : RightAction G X) [DecidableEq X] (s : Finset X) (t : Finset (Off s))

theorem puncture_atPoints :
    ((ρ.puncture s).atPoints t).map (ρ.atPoints s).subtype =
      ρ.atPoints (s ∪ t.image Subtype.val) := by
  ext g
  rw [mem_atPoints,Finset.forall_mem_union]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(ρ.mem_atPoints _ _).mp a.property,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact congrArg Subtype.val (((ρ.puncture s).mem_atPoints _ _).mp ha _ hy)
  · rintro ⟨hs,ht⟩
    let a : ρ.atPoints s := ⟨g,(ρ.mem_atPoints _ _).mpr hs⟩
    exact ⟨a,((ρ.puncture s).mem_atPoints _ _).mpr (fun y hy =>
      Subtype.ext (ht _ (Finset.mem_image_of_mem _ hy))),rfl⟩

variable {ρ s t} [Finite G] [Group.IsPerfect T] {p : G →* T} {k : ℕ}

theorem Covers.puncture_lift (h : ρ.Covers p k) (hs : s.card + t.card ≤ k) :
    ((ρ.puncture s).pointLift (p.comp (ρ.atPoints s).subtype) t).map (ρ.atPoints s).subtype =
      ρ.pointLift p (s ∪ t.image Subtype.val) := by
  unfold pointLift
  rw [Simple.coreLift.subtype p _ _ (h.puncture hs t le_rfl),puncture_atPoints]

theorem Covers.puncture_fixed (h : ρ.Covers p k) (hs : s.card + t.card ≤ k) (y : Off s) :
    y ∈ (ρ.puncture s).liftFixed (p.comp (ρ.atPoints s).subtype) t ↔
      y.val ∈ ρ.liftFixed p (s ∪ t.image Subtype.val) := by
  simp only [liftFixed,Set.mem_ofPred_eq]
  rw [← h.puncture_lift hs,Subgroup.map_le_iff_le_comap]
  constructor
  · intro ht a ha
    exact congrArg Subtype.val (show (ρ.puncture s).act y a = y from ht ha)
  · intro ht a ha
    exact Subtype.ext (show ρ.act y.val a.val = y.val from ht ha)

end RightAction
end GI
