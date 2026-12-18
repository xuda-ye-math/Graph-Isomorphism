import GITheory.Group.Height.Outer.PSL.Normalizer.Graph
import GITheory.Group.Simple.Outer

/-!
# The diagonal and graph images modulo inner automorphisms

General linear conjugation factors through the determinant after
quotienting by inner automorphisms. Adjoining inverse transpose increases
the derived length of this image by at most one.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix Matrix.SpecialLinearGroup GI.Simple Subgroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

def glOuter : GL ι F →* Outer (ProjectiveSpecialLinearGroup ι F) :=
  (QuotientGroup.mk' (inner _)).comp glConj

theorem glOuter_eq {g h : GL ι F}
    (he : GeneralLinearGroup.det g = GeneralLinearGroup.det h) : glOuter g = glOuter h := by
  have hd : g * h⁻¹ ∈ (toGL : SpecialLinearGroup ι F →* GL ι F).range := by
    rw [range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨x,hx⟩ := hd
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨LinearRoot.proj ι F x,?_⟩
  change MulAut.conj _ = glConj g / glConj h
  rw [← glConj_toGL,hx,div_eq_mul_inv,map_mul,map_inv]

theorem glOuter_comm (g h : GL ι F) : glOuter g * glOuter h = glOuter h * glOuter g := by
  rw [← map_mul,← map_mul]
  apply glOuter_eq
  rw [map_mul,map_mul,mul_comm]

def graphOuter : Outer (ProjectiveSpecialLinearGroup ι F) :=
  QuotientGroup.mk' (inner _) graph

theorem graphOuter_conj (g : GL ι F) :
    graphOuter * glOuter g * graphOuter⁻¹ = glOuter (graphGL g) := by
  rw [mul_inv_eq_iff_eq_mul]
  simp only [glOuter,graphOuter,MonoidHom.comp_apply,← map_mul, graph_glConj]

theorem graphOuter_normalizes :
    graphOuter (ι := ι) (F := F) ∈ normalizer (glOuter (ι := ι) (F := F)).range := by
  rw [mem_normalizer_iff]
  intro z
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨graphGL g,(graphOuter_conj g).symm⟩
  · rintro ⟨g,hg⟩
    refine ⟨graphGL g,?_⟩
    have hh := graphOuter_conj (graphGL g)
    rw [graphGL_twice,hg] at hh
    apply (MulAut.conj graphOuter).injective
    rw [MulAut.conj_apply,MulAut.conj_apply,hh]

theorem derived_sup_cyclic {G : Type*} [Group G] (N : Subgroup G)
    (s : G) (hn : s ∈ normalizer (N : Set G)) (hc : IsMulCommutative N) :
    Subgroup.derivedSeries (N ⊔ zpowers s : Subgroup G) 2 = ⊥ := by
  let J := N ⊔ zpowers s
  have hN : N ≤ J := le_sup_left
  have hS : zpowers s ≤ J := le_sup_right
  have : (N.subgroupOf J).Normal :=
    (normal_subgroupOf_iff_le_normalizer hN).mpr (sup_le le_normalizer (zpowers_le.mpr hn))
  have htop : N.subgroupOf J ⊔ (zpowers s).subgroupOf J = ⊤ :=
    (subgroupOf_sup hN hS).symm.trans (subgroupOf_self J)
  have hs : IsMulCommutative ((zpowers s).subgroupOf J) := by
    apply isMulCommutative_iff.mpr
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (mem_subgroupOf.mp a.property)
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (mem_subgroupOf.mp b.property)
    change a.val.val * b.val.val = b.val.val * a.val.val
    rw [← hi,← hj]
    exact (Commute.refl s).zpow_zpow _ _
  have hd := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top htop
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_one,commutator_eq_bot_iff_le_centralizer]
  intro x hx
  apply mem_centralizer_iff.mpr
  intro y hy
  apply Subtype.ext
  exact (mem_centralizer_iff.mp (le_centralizer_iff_isMulCommutative.mpr hc
    (mem_subgroupOf.mp (hd hx)))) y.val (mem_subgroupOf.mp (hd hy))

def diagonalGraph : Subgroup (Outer (ProjectiveSpecialLinearGroup ι F)) :=
  glOuter.range ⊔ zpowers graphOuter

theorem diagonalGraph_derived :
    Subgroup.derivedSeries (diagonalGraph (ι := ι) (F := F)) 2 = ⊥ := by
  apply derived_sup_cyclic _ _ graphOuter_normalizes
  apply isMulCommutative_iff.mpr
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
  exact Subtype.ext (glOuter_comm g h)

theorem diagonalGraph_solvable :
    Group.IsSolvable (diagonalGraph (ι := ι) (F := F)) :=
  (Group.isSolvable_def _).mpr ⟨2,diagonalGraph_derived⟩

end GI.Height.OuterBudget.Projective
