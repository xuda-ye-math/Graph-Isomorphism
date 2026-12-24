import Isomorphism.LogSquared.TableWidth
import GITheory.Table.Block.Sections

/-!
# Bounding a scan by its image, independently of the cutoff

The visible quotient need not act faithfully. Every child image is a
section of this quotient. A successful scan returns a stage of the
Schreier search, so it cannot list more lifts than image elements.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d m n : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem visible_child (p : Layer ρ σ) (a : Fin m) (hf : μ.ker ≤ ρ.toPerm.ker) :
    IsSection L (p.children a).action.toPerm.range := by
  let π := (p.children a).action.toPerm
  apply IsSection.of_ker_le (μ.comp (σ.stabilizer a).subtype) _ π.rangeRestrict_surjective
  rw [π.ker_rangeRestrict]
  exact child_fixed p a hf

theorem list_length (ρ : RightAction G (Fin n)) (gens : List G)
    {u : ℕ} {l : List G} (h : Image.list ρ gens u = some l) :
    l.length ≤ Nat.card ρ.toPerm.range := by
  cases u with
  | zero => contradiction
  | succ k =>
    unfold Image.list Bounded.representatives at h
    obtain ⟨_,i,rfl,_⟩ := Bounded.search_success (n := 0) h (by simp [Sift.stages])
    exact Image.stage_bound ρ gens i

def SmallImages (d m v : ℕ) (L : Type) [Group L] : Prop :=
  ∀ {H : Type} [Group H] {b : ℕ} (α : RightAction H (Fin b)),
    α.Primitive → IsSection L α.toPerm.range → d < b → b ≤ m →
    Nat.card α.toPerm.range ≤ v

theorem small_order (hg : GammaHat d L) {v : ℕ} (h : Nat.card L ≤ v) :
    SmallImages d m v L := by
  have := hg.1
  intro H _ b α hp hi _ _
  exact hi.card_le.trans h

theorem nilpotent [Group.IsNilpotent L] (hg : GammaHat d L) :
    SmallImages d m 0 L := by
  intro H _ b α hp hi hl _
  have := hi.nilpotent
  exact False.elim (hl.not_ge (Image.short_of_nilpotent _ hp.range (hg.section_of hi)))

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
end
