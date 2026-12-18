import GITheory.Group.Simple.Lines

/-!
# Permutation actions after deleting fixed letters

A pointwise stabilizer acts faithfully on the complement of its
chosen letters whenever the original action is faithful. Full image
after all small tests passes to this action, deducting one unit per
deleted letter.
-/

namespace GI.RightAction

variable {G X T : Type*} [Group G] [Group T] (ρ : RightAction G X) (s : Finset X)

abbrev Off := {x : X // x ∉ s}

def puncture : RightAction (ρ.atPoints s) (Off s) where
  act x g := ⟨ρ.act x.val g.val, by
    intro h
    have he := (ρ.actEquiv g.val).injective
      (show ρ.actEquiv g.val (ρ.act x.val g.val) = ρ.actEquiv g.val x.val from
        (ρ.mem_atPoints _ _).mp g.property _ h)
    exact x.property (he ▸ h)⟩
  act_one _ := Subtype.ext (ρ.act_one _)
  act_mul _ _ _ := Subtype.ext (ρ.act_mul _ _ _)

@[simp] theorem puncture_act (y : Off s) (g : ρ.atPoints s) :
    ((ρ.puncture s).act y g).val = ρ.act y.val g.val := rfl

theorem off_card [Finite X] : Nat.card (Off s) = Nat.card X - s.card := by
  classical
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x => x ∈ s),Fintype.card_coe]

variable {ρ s}

theorem puncture_faithful (hf : Function.Injective ρ.toPerm) (s : Finset X) :
    Function.Injective (ρ.puncture s).toPerm := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply hf
  change ρ.toPerm g.val = ρ.toPerm 1
  rw [map_one,← MonoidHom.mem_ker,ker_iff_fixed]
  intro y
  by_cases hy : y ∈ s
  · exact (ρ.mem_atPoints _ _).mp g.property y hy
  · exact congrArg Subtype.val (((ρ.puncture s).ker_iff_fixed g).mp hg ⟨y,hy⟩)

theorem Covers.puncture {p : G →* T} {k m : ℕ} (h : ρ.Covers p k) (hs : s.card + m ≤ k) :
    (ρ.puncture s).Covers (p.comp (ρ.atPoints s).subtype) m := by
  classical
  intro t ht
  apply top_unique
  intro a _
  let Y := t.image (fun y : Off s => y.val)
  have hy : (s ∪ Y).card ≤ k :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
      (show Y.card ≤ m from Finset.card_image_le.trans ht) _).trans hs)
  obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp (show a ∈ (ρ.atPoints (s ∪ Y)).map p from
    (h _ hy).symm ▸ Subgroup.mem_top _)
  let b : ρ.atPoints s := ⟨g,ρ.atPoints_anti Finset.subset_union_left hg⟩
  refine ⟨b,((ρ.puncture s).mem_atPoints t b).mpr ?_,rfl⟩
  intro y hy'
  exact Subtype.ext ((ρ.mem_atPoints _ _).mp hg y.val
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy')))

theorem Double.puncture (hd : ρ.Double) (x : X) : (ρ.puncture {x}).Transitive := by
  intro y z
  have hx (a : Off {x}) : x ≠ a.val := fun he => a.property (Finset.mem_singleton.mpr he.symm)
  obtain ⟨g,hg,hgz⟩ := hd (hx y) (hx z)
  have hm : g ∈ ρ.atPoints {x} := (ρ.mem_atPoints _ _).mpr
    (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hg)
  exact ⟨⟨g,hm⟩,Subtype.ext hgz⟩

end GI.RightAction
