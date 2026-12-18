import GITheory.Auxiliary.Radical.Image
import GITheory.Auxiliary.Radical.Nonsemi

/-!
# The rectangular obstruction after the spatial test

A nonzero radical of the generated algebra forces either a strict
left ideal or a nonzero off-diagonal component. Every permitted hit
sends the same source component to its specified target by the original
linear action. Both endpoints are nonzero.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

open Commutant

variable (s : L.Section) {a : G} {g h : L.motions}


namespace Corner

variable {K} (D : K.Corner) {v : L.V}

theorem off_diagonal (φ : K.forms s) (x : W M) :
    φ.val (D.component s v) x = φ.val v (x*D.e.val)*D.f.val := by
  rw [D.eval,K.post_apply,K.pre_apply]

theorem commutes (hc : D.cuts s v) (hz : D.component s v = 0) :
    ∀ t ∈ K.generated s v, t*LinearMap.mulRight F D.f.val =
      LinearMap.mulRight F D.f.val*t := by
  have h : K.generated s v ≤
      Subalgebra.centralizer F ({LinearMap.mulRight F D.f.val} : Set (End F (W M))) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨b,φ⟩,rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ rfl
    apply LinearMap.ext
    intro x
    have hm : φ.val v ∈ K.generated s v := Algebra.subset_adjoin
      ⟨(0,φ),zero_add _⟩
    have he : φ.val v (x*D.e.val)*D.f.val = 0 := by
      rw [← D.off_diagonal s φ,hz,map_zero]
      rfl
    change φ.val v (x*(1-D.f.val))*D.f.val = 0 at he
    rw [mul_sub,mul_one,map_sub,sub_mul,D.stable s hc _ hm,sub_eq_zero] at he
    change (b.val x + φ.val v x)*D.f.val =
      b.val (x*D.f.val) + φ.val v (x*D.f.val)
    rw [add_mul,he,(criterion _).mp b.property _ _ D.f.property]
  exact fun _ ht => (((Subalgebra.mem_centralizer_iff F).mp (h ht)) _ rfl).symm

theorem nonzero [Finite M] (hc : D.cuts s v)
    (hr : Ring.jacobson (K.generated s v) ≠ ⊥) : D.component s v ≠ 0 := by
  intro hz
  exact Residue.Radical.no_projection _ hr (LinearMap.mulRight F D.f.val)
    (D.into s hc) (fun x hx => (hc x).mp hx) (D.commutes s hc hz)

end Corner

variable [Finite M] {w : L.V} (hw : L.linear w = L.delta) (y : L.V)

include hw in
theorem rectangle [IsSemisimpleRing K.coeff] (hr : Ring.jacobson (K.generated s (-w)) ≠ ⊥) :
    (¬ (K.imageIdeal s (-w)).IsTwoSided ∧
      ∀ i g, K.valid i g → S.hits w i g y →
        (K.imageSpace s (-w)).map (LinearMap.mulRight F (L.image g).val) =
          K.imageSpace s y) ∨
    ∃ D : K.Corner, D.cuts s (-w) ∧ D.e ≠ 0 ∧ D.f ≠ 0 ∧ D.component s (-w) ≠ 0 ∧
      ∀ i g, K.valid i g → S.hits w i g y →
        K.imageSpace s (-w) = K.imageSpace s y ∧
        L.act g (D.component s (-w)) = D.component s y := by
  by_cases h : (K.imageIdeal s (-w)).IsTwoSided
  · obtain ⟨D,hc⟩ := K.has_corner s h
    have hn := D.nonzero s hc hr
    obtain ⟨he,hf⟩ := D.endpoints s hn
    refine Or.inr ⟨D,hc,he,hf,hn,fun _ _ hg hh => ⟨?_,D.necessary s hw hg hh⟩⟩
    exact (D.unchanged s hc _).symm.trans (K.transport_image s hw hg hh)
  · exact Or.inl ⟨h,fun _ _ => K.transport_image s hw⟩

theorem coefficient_descent (hr : Ring.jacobson K.coeff ≠ ⊥) :
    ¬ (Obstruction.ideal K.coeff).IsTwoSided ∧ ∀ i g, K.valid i g →
      (Obstruction.space K.coeff).map (LinearMap.mulRight F (L.image g).val) =
        Obstruction.space K.coeff :=
  ⟨(Obstruction.descent K.coeff hr).1,fun _ _ hg =>
    Obstruction.forced (K.normal hg)⟩

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
