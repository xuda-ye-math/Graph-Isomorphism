import GIReduce.Bound.LogSquared.Wide.Passes
import Isomorphism.LogSquared.ExplicitWhole
import GIMachine.Window.LogSquared.Plain

/-!
# Faithful and explicit transport with polynomially many rows

One pair of short programs and four running-time exponents work at
every degree. The projection with no cyclic denominator is local and
may use the polynomial width bound. Recursive children always use d.
The costs below are dialogue costs. The two short programs have bit
semantics, while the other operations still need implementations.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window
open GI.RAM GI.RAM.LogSquaredWindow
open GI.LogSquared.Exact (cutA cutB wholeA wholeB arity)

theorem fixed_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (ports : Stacks.Ports) (B : Cyclic.Block) (layerCode : Program)
    (hL : OnLayer ports B layerCode) (k : ℕ) (c : Rules) (w e a b m u i l : ℕ) :
    ∃ (D : Direct (cutoff (params c w e).domains)) (leafCode : Program) (α β γ δ : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Solver c d w) (U : Cyclic.Plain (width d w) c.index),
    Correct A → Priced A a b m u → ∀ hu : U.Correct, U.Priced i l →
    let S := Cyclic.Plain.extend B U e hu
    let T := passes A hd e S (Cyclic.Plain.correct B U hu e)
    let E := Pass.join T hd
    Live k E D leafCode ∧
    (∀ x : Faithful.Input d,
      let r := (E.driver D (by omega)).solve x
      x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧ r.tree.Branches (frame d).sc.P 0 (arity m u) ∧
      r.tree.cost ≤ LogSquaredBudget α β x.degree d) ∧
    ∀ {s : ℕ} {K : Cover (Fin s)} (hc : GammaHat d K.denote) (q : Explicit.Request K),
      Explicit.Complete K q.solutions (Explicit.result T D main hd hc q) ∧
      Explicit.charge T D main hd hc q ≤ LogSquaredBudget γ δ (Explicit.size d K q) d := by
  obtain ⟨D,R,hR⟩ := dispatch h k (params c w e).domains
  let p := params c w e
  let j := (i+(0+0)*l)+((0+0)+(0+B.fee))
  let v := (0+(13+2+1)*l)+((1+e)+(1+0)+1)+1
  let g := wholeA c a m (j*(w+1+2)^2) v e
  let t := wholeB c b m v e
  let α := Pass.workA p (cutA c a b e) g t + D.fee
  let β := Pass.workB p (cutB c b m e) (2*m) t + arity m u+1+1+4*(2*arity m u)
  let γ := Whole.priceA p (cutA c a b e) g t D.fee
  let δ := Whole.priceB p (cutB c b m e) (2*m) (2*u) t m
  refine ⟨D,R,α,β,Matching.totalA Matching.rates γ,
    Matching.totalB Matching.rates (Matching.packetPower 1) (13*δ),hL,?_⟩
  intro d hd A U ha hw hu hp
  let S := Cyclic.Plain.extend B U e hu
  have hs := Cyclic.Plain.correct B U hu e
  let T := passes A hd e S hs
  have ok := correct A hd e S hs ha
  have hc := priced A hd e S hs hw (Cyclic.Plain.priced B U hu e hp)
  refine ⟨live hR (by omega) (Pass.priced T hd hc),?_,?_⟩
  · intro x
    obtain ⟨good,tree,cost⟩ := Pass.closed T hd hc ok D x
    exact ⟨good,x.none_iff _ good,((Pass.join T hd).driver D (by omega)).degree_eq x,tree,cost⟩
  intro s K hK q
  exact Explicit.from_passes T D hc ok main hd hK q

theorem joint_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (ports : Stacks.Ports) (k : ℕ) (c : Rules) (w e a b m u i l : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program)
      (D : Direct (cutoff (params c w e).domains)) (leafCode : Program) (α β γ δ : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Solver c d w) (U : Cyclic.Plain (width d w) c.index),
    Correct A → Priced A a b m u → ∀ hu : U.Correct, U.Priced i l →
    let S := Cyclic.Plain.extend B U e hu
    let T := passes A hd e S (Cyclic.Plain.correct B U hu e)
    let E := Pass.join T hd
    Live k E D leafCode ∧
    (∀ x : Faithful.Input d,
      let r := (E.driver D (by omega)).solve x
      x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧ r.tree.Branches (frame d).sc.P 0 (arity m u) ∧
      r.tree.cost ≤ LogSquaredBudget α β x.degree d) ∧
    ∀ {s : ℕ} {K : Cover (Fin s)} (hc : GammaHat d K.denote) (q : Explicit.Request K),
      Explicit.Complete K q.solutions (Explicit.result T D main hd hc q) ∧
      Explicit.charge T D main hd hc q ≤ LogSquaredBudget γ δ (Explicit.size d K q) d := by
  obtain ⟨B,L,hL⟩ := cyclic h ports
  exact ⟨B,L,fixed_calls h main ports B L hL k c w e a b m u i l⟩

end GI.LogSquared.Wide
end
