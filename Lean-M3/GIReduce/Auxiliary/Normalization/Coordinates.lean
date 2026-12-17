import GIReduce.Auxiliary.Normalization.Terminal
import GITheory.Group.Services.Search.Lifts

/-!
# The inverse map from the normalized product

Read a coordinate tuple on the disjoint union of its cell domains.
Paired sifting on this union and the original alphabet recovers the
unique element of the current subgroup, using its listed generators.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X}
  {s : ℕ} {f : Frame π s}

def Data.domain (D : Data π) : Service.Domain G X where
  ρ := RightAction.ofPerm π
  faithful := by rw [RightAction.toPerm_ofPerm]; exact D.inj
  points := D.letters.points
  covers := D.letters.full
  nodup := D.letters.distinct

namespace Frame

variable (f)

abbrev Alphabet := Σ i : f.Labels, ↥i.val.points

def embed : f.Product →* Perm f.Alphabet where
  toFun t := Equiv.sigmaCongrRight fun i => (t i).val
  map_one' := by
    apply Perm.ext
    rintro ⟨i,y⟩
    rfl
  map_mul' t u := by
    apply Perm.ext
    rintro ⟨i,y⟩
    rfl

theorem embed_injective : Function.Injective f.embed := by
  intro t u he
  funext i
  apply Subtype.ext
  apply Perm.ext
  intro y
  have h : (⟨i,(t i).val y⟩ : f.Alphabet) = ⟨i,(u i).val y⟩ :=
    DFunLike.congr_fun he ⟨i,y⟩
  exact eq_of_heq (Sigma.mk.inj h).2

theorem alphabet_size : Fintype.card f.Alphabet ≤ s := by
  simpa only [Alphabet,Fintype.card_sigma,Fintype.card_coe,Cell.size] using f.total_size

def labels : List f.Labels :=
  f.cells.attach.map fun c => ⟨c.val,List.mem_toFinset.mpr c.property⟩

theorem label_mem (i : f.Labels) : i ∈ f.labels :=
  List.mem_map.mpr ⟨⟨i.val,f.listed i⟩,List.mem_attach _ _,rfl⟩

def domain (d : GI.Tables.Subset.Domain X) : Service.Domain f.Product f.Alphabet where
  ρ := RightAction.ofPerm f.embed
  faithful := by rw [RightAction.toPerm_ofPerm]; exact f.embed_injective
  points := (f.labels.flatMap fun i => (i.val.letters d).map (Sigma.mk i)).dedup
  covers := by
    rintro ⟨i,y⟩
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨i,f.label_mem i,List.mem_map.mpr ⟨y,i.val.lists d y,rfl⟩⟩)
  nodup := List.nodup_dedup _

end Frame

namespace Path

variable [Fintype X] (x : Path π s) (D : Data π) (h : x.frame.Normal)

def back := (D.domain.restrict x.frame.K).lift (x.frame.domain D.letters) h.coordinates x.localList

theorem back_spec (t : x.frame.Product) : h.coordinates (x.back D h t) = t :=
  (D.domain.restrict x.frame.K).lift_eq _ _ _ x.local_top h.bijective.2 t

def equivalence : x.frame.K ≃* x.frame.Product where
  toFun := h.coordinates
  invFun := x.back D h
  left_inv _ := h.bijective.1 (x.back_spec D h _)
  right_inv := x.back_spec D h
  map_mul' := map_mul _

end Path

end GI.Auxiliary.Normalization
