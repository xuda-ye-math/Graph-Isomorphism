import GIReduce.Abelian.Preliminary.Split.Restrict

/-!
# Centers after restricting to the block kernel

The containing center and the center of the restriction coincide
because the accepted subgroup is wholly contained in the block kernel.
-/

namespace GI.Abelian.Preliminary.Split.Row

open GI.Service GI.Faithful Subgroup

variable {J : Type} [Group J] {R E : Subgroup J}

theorem center_restrict (hle : E ≤ R) :
    ((Subgroup.center E).map E.subtype).subgroupOf R =
      (Subgroup.center (E.subgroupOf R)).map (E.subgroupOf R).subtype := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    change y.val = x.val at he
    have hx : x.val ∈ E := he ▸ y.property
    refine ⟨⟨x,hx⟩,mem_center_iff.mpr fun z => Subtype.ext (Subtype.ext ?_),rfl⟩
    have hc := congrArg Subtype.val (mem_center_iff.mp hy ⟨z.val.val,z.property⟩)
    change z.val.val * x.val = x.val * z.val.val
    rw [← he]
    exact hc
  rintro ⟨y,hy,rfl⟩
  refine ⟨⟨_,y.property⟩,mem_center_iff.mpr fun z => Subtype.ext ?_,rfl⟩
  exact congrArg (fun u : E.subgroupOf R => u.val.val)
    (mem_center_iff.mp hy ⟨⟨z.val,hle z.property⟩,z.property⟩)

variable {D : Type} [Group D] {m : ℕ} (A : Domain D (Fin m))
    {r : Row D} {s : List D} {p : D →* R} {q : r.H →* J}
    (h : r.Valid s R p q) (hs : listGroup s = ⊤)
    [Finite J] [E.Normal] (ha : Heavy.Accept E)

include h hs ha in
theorem Valid.centers (hle : E ≤ R) :
    listGroup (r.pull A s r.center) =
      ((Subgroup.center (E.subgroupOf R)).map (E.subgroupOf R).subtype).comap p := by
  rw [h.pull_eq A hs (h.center_eq ha),center_restrict hle]

end GI.Abelian.Preliminary.Split.Row
