import GIReduce.Bound.Ordinary.Elementary.PrincipalImage

/-!
# Two exact interpretations of the residual cocycle

The affine equation descends to the denoted first projection, and
also to the faithful linear image. Each equality of fibers is an
equality on the original cover. No orbit representatives are assumed
to have been supplied for either interpretation.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (z : q.leaf.job.Shape)

include z in
theorem on_first :
    let N := q.leaf.frame
    let x := q.leaf.job
    ∃ (ρ : LinearRight (ZMod (B.characteristic U)) q.denote.range N.V)
      (f : q.denote.range → N.V),
      ρ.Simple ∧ ρ.Cocycle f ∧
      (∀ g, ρ.act (q.denote.rangeRestrict g) = N.action.act g ∧
        f (q.denote.rangeRestrict g) = x.f g) ∧
      (Principal ρ f ↔ Principal N.action x.f) ∧
      q.denote.rangeRestrict ⁻¹' {g | f g = x.target} = x.solutions := by
  have h : Silent q.leaf.frame.action q.leaf.job.f q.denote.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact z.silent_of_kills q.leaf.simple fun _ hg =>
      (q.first_silent z).1 _ (q.denote_kernel hg)
  obtain ⟨ρ,f,hf,hc,hs,hp,he⟩ :=
    q.leaf.job.descends _ h q.denote.rangeRestrict_surjective
  exact ⟨ρ,f,hs.mpr q.leaf.simple,hc,hf,hp,he⟩

include z in
theorem on_faithful :
    let N := q.leaf.frame
    let x := q.leaf.job
    let L := N.action.left
    ∃ (ρ : LinearRight (ZMod (B.characteristic U)) L.range N.V)
      (f : L.range → N.V),
      ρ.left = L.range.subtype ∧ Function.Injective ρ.left ∧ ρ.Simple ∧
      ρ.Cocycle f ∧
      (∀ g, ρ.act (L.rangeRestrict g) = N.action.act g ∧
        f (L.rangeRestrict g) = x.f g) ∧
      (Principal ρ f ↔ Principal N.action x.f) ∧
      L.rangeRestrict ⁻¹' {g | f g = x.target} = x.solutions := by
  let N := q.leaf.frame
  let L := N.action.left
  have h : Silent N.action q.leaf.job.f L.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact z.silent q.leaf.simple
  obtain ⟨ρ,f,hf,hc,hs,hp,he⟩ := q.leaf.job.descends _ h L.rangeRestrict_surjective
  have hi : ρ.left = L.range.subtype := by
    apply MonoidHom.ext
    intro a
    obtain ⟨g,rfl⟩ := L.rangeRestrict_surjective a
    apply LinearEquiv.ext
    intro y
    rw [ρ.left_apply,← map_inv,(hf _).1]
    rfl
  exact ⟨ρ,f,hi,hi.symm ▸ L.range.subtype_injective,hs.mpr q.leaf.simple,hc,hf,hp,he⟩

end GI.Faithful.Ordinary.Elementary.Task
