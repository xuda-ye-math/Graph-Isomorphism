import GITheory.Auxiliary.Radical.Rectangle
import GITheory.Auxiliary.Radical.System

/-!
# The congruence for the original two coefficient families

One rule simultaneously tests all the permutations at the next
radical power. The statement below quantifies only over a matched
preceding power and a target normalized modulo that power.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G H : Type*} [Group G] [Group H] {L : Layer F M}

namespace System

variable (S : L.System G H) [Finite M]

theorem has_lift (x : G × H) :
    S.left.congruent S.right L.before 1 x ↔ ∃ g, S.valid x g := by
  constructor
  · rintro ⟨p,b,hp,hb,he⟩
    rw [mul_one] at he
    exact ⟨S.make p b hp hb he,hp,hb⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,_,hg.1,hg.2,by rw [mul_one]; exact L.agree g⟩

variable (t : L.Target)

theorem initial [IsSemisimpleRing L.base] (pick : ∀ x, {g // S.valid x g})
    (s : L.Section) {w : L.V} (hw : L.linear w = L.delta) :
    let R := (S.lifts pick).initial.rule s hw (t.moved w)
    R.Unital ∧ ∀ x, R.spatial x ↔ S.left.congruent S.right L.after t.u x := by
  let K := (S.lifts pick).initial
  let : IsSemisimpleRing K.coeff := inferInstanceAs (IsSemisimpleRing L.base)
  intro R
  refine ⟨K.unital s hw _,fun x => ?_⟩
  exact (K.spatial_exact s hw t (fun _ _ h _ => h) x).trans (S.after_iff t pick x).symm

theorem specification [IsSemisimpleRing L.base]
    (h : ∀ x, S.left.congruent S.right L.before 1 x) :
    ∃ (pick : ∀ x, {g // S.valid x g}) (s : L.Section) (w : L.V) (hw : L.linear w = L.delta),
    let R := (S.lifts pick).initial.rule s hw (t.moved w)
    R.Unital ∧ ∀ x, R.spatial x ↔ S.left.congruent S.right L.after t.u x := by
  have lift := fun x => (S.has_lift x).mp (h x)
  let pick := fun x => Classical.indefiniteDescription _ (lift x)
  let s : L.Section := ⟨Function.surjInv L.onto,Function.surjInv_eq L.onto⟩
  obtain ⟨w,hw⟩ := L.inner
  exact ⟨pick,s,w,hw,S.initial t pick s hw⟩

end System

end Layer

end GI.Auxiliary.Radical
