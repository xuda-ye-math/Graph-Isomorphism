import GIReduce.Abelian.Preliminary.Split.Row

/-!
# Recovering the three row denominators from containing images

Quotienting a containing image by the indicated subgroup supplies
the coordinate map needed by a restriction sift. No surjectivity onto
the containing image is required from the block kernel. This matters
for the centralizer, which need not be contained in the block kernel.
-/

namespace GI.Abelian.Preliminary.Split.Row

open GI.Service GI.Faithful Subgroup

variable {D : Type} [Group D] {m : ℕ} (A : Domain D (Fin m))
    (r : Row D) (s : List D)

def pull (t : List r.H) :=
  Cover.restriction s t r.lift A.ρ.toPerm r.view.ρ.toPerm

theorem pull_length (t : List r.H) :
    (r.pull A s t).length ≤ s.length + t.length +
      (r.degree + (m+r.degree))*((m+r.degree)+r.degree) :=
  Cover.restriction_length _ _ _ _ _ A.faithful r.view.faithful

variable {r s} {J : Type} [Group J] {R : Subgroup J} {p : D →* R}
    {q : r.H →* J} (h : r.Valid s R p q) (hs : listGroup s = ⊤)

include h hs

theorem Valid.pull_eq {W : Subgroup J} [W.Normal] {t : List r.H}
    (ht : listGroup t = W.comap q) :
    listGroup (r.pull A s t) = (W.subgroupOf R).comap p := by
  let f := (QuotientGroup.mk' W).comp q
  let g := (QuotientGroup.mk' W).comp (R.subtype.comp p)
  have hN : listGroup t = f.ker := by
    rw [ht]
    ext x
    exact (QuotientGroup.eq_one_iff (q x)).symm
  have ha : ∀ x ∈ s, f (r.lift x) = g x :=
    fun x hx => congrArg (QuotientGroup.mk' W) (h.lifts x hx)
  rw [pull,Cover.restriction_exact _ _ _ f g ha hN _ _ A.faithful r.view.faithful,
    hs,top_inf_eq]
  ext x
  exact QuotientGroup.eq_one_iff (p x).val

variable [Finite J] {E : Subgroup J} [E.Normal] (ha : Heavy.Accept E)
include ha

theorem Valid.residual :
    listGroup (r.pull A s r.large) = (E.subgroupOf R).comap p :=
  h.pull_eq A hs (h.large_eq ha)

theorem Valid.action (hle : E ≤ R) :
    listGroup (r.pull A s r.centralizer) =
      (Subgroup.centralizer (E.subgroupOf R : Set R)).comap p := by
  rw [h.pull_eq A hs (h.centralizer_eq ha)]
  ext x
  constructor
  · intro hx
    exact mem_centralizer_iff.mpr fun y hy => Subtype.ext
      (mem_centralizer_iff.mp hx y.val hy)
  intro hx
  apply mem_centralizer_iff.mpr
  intro y hy
  exact congrArg Subtype.val (mem_centralizer_iff.mp hx ⟨y,hle hy⟩ hy)

end GI.Abelian.Preliminary.Split.Row
