import GIMachine.Window.LogSquared.Cyclic
import GIMachine.Window.LogSquared.Reach
import GIReduce.Bound.LogSquared.Cyclic.Price

/-!
# Faithful descent with just the plain small-index projection

Both short routines have fixed programs before d and the packet are
chosen. The remaining services and the enclosing machine are separate
obligations. The exponent e also covers the local cyclic conversions.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window GI.LogSquared
open GI.LogSquared.Exact (params passes arity timeA timeB)

theorem plain {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (ports : Stacks.Ports) (k : ℕ) (c : Rules) (e a b m u i l : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program) (w v : ℕ)
      (D : Direct (cutoff (params c e w v).domains)) (leafCode : Program),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (U : Cyclic.Plain d c.index),
    A.Correct → LogSquared.Exact.Priced A a b m u →
    ∀ hu : U.Correct, U.Priced i l →
    let S := Cyclic.Plain.extend B U e hu
    let T := Pass.join (passes (i := w) (l := v) hd A e S) hd
    Live k T D leafCode ∧ ∀ x : Faithful.Input d,
      let r := (T.driver D (by omega)).solve x
      x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧ r.tree.Branches (frame d).sc.P 0 (arity m u) ∧
      r.tree.cost ≤ LogSquaredBudget (timeA c a b m w v e D.fee)
        (timeB c b m u w v e) x.degree d := by
  obtain ⟨B,L,hL⟩ := cyclic h ports
  let w := (i+(0+0)*l)+((0+0)+(0+B.fee))
  let v := (0+(13+2+1)*l)+((1+e)+(1+0)+1)+1
  obtain ⟨D,R,hR⟩ := uniform h k c e a b m u w v
  refine ⟨B,L,w,v,D,R,hL,?_⟩
  intro d hd A U ha hw hu hp
  exact hR d hd A (Cyclic.Plain.extend B U e hu) ha hw
    (Cyclic.Plain.correct B U hu e) (Cyclic.Plain.priced B U hu e hp)

end GI.RAM.LogSquaredWindow
