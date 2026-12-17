import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Collection
import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Existence

/-!
# The normalized split Bruhat decomposition

The middle element is unique even without a restriction on the
left factor. Imposing the opposite condition gives a unique triple
over any coefficient field.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K]

theorem split_monomial_existsUnique (g : Rep b K) (hg : g ∈ group b K) :
    ∃! n : monomial b K, ∃ u ∈ (splitDatum b K).U, ∃ v ∈ (splitDatum b K).U,
      g = u * n.val * v := by
  obtain ⟨u,hu,n,hn,v,hv,he⟩ := split_cells b K (split_support b K) g hg
  refine ⟨⟨n,hn⟩,⟨u,hu,v,hv,he⟩,?_⟩
  rintro m ⟨x,hx,y,hy,hm⟩
  exact cell_monomial_unique hx hy hu hv m ⟨n,hn⟩ (hm.symm.trans he)

theorem split_cell_existsUnique (g : Rep b K) (hg : g ∈ group b K) :
    ∃! t : Rep b K × monomial b K × Rep b K,
      t.1 ∈ (splitDatum b K).U ∧ t.2.2 ∈ (splitDatum b K).U ∧
      g = t.1 * t.2.1.val * t.2.2 ∧
      t.2.1.val⁻¹ * t.1 * t.2.1.val ∈ (splitDatum b K).opposite := by
  obtain ⟨u,hu,n,v,hv,he,hn⟩ := cell_exists (split_positive_partition b K) g hg
  refine ⟨(u,n,v),⟨hu,hv,he,hn⟩,?_⟩
  rintro ⟨x,m,y⟩ ⟨hx,hy,hm,hc⟩
  obtain ⟨hl,hm',hr⟩ := cell_unique hx hy hu hv m n hc hn (hm.symm.trans he)
  exact Prod.ext hl (Prod.ext hm' hr)

end GI.Geck.Bruhat
