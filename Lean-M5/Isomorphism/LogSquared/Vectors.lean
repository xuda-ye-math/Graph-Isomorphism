import Isomorphism.LogSquared.Homogeneous
import Isomorphism.LogSquared.InternalService

/-!
# Closing the vector calls in both structural dialogues

There is no oracle for linear or affine vector transport. Two specific
central-cover statements still occur in addition to classification.
The wide continuation and the local bit implementations remain open.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window
open GI.RAM GI.RAM.LogSquaredWindow
open GI.LogSquared.Exact (arity)

open GI.LogSquared.Models GI.LogSquared.Coordinates.Native
open GI.LogSquared.Positions.Mixed.Chart

theorem vector_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (ports : Stacks.Ports) (k : ℕ) (c : Rules)
    (w e a b m u : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program)
      (D : Direct (cutoff (params c w e).domains)) (leafCode : Program) (α β γ δ : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Solver c d w), Correct A → Priced A a b m u →
    let Q := service main cov pol B (width d w) (c.index+3) 1
    let j₀ := expenseA (c.index+3) B.fee scalarCoefficient tracePower
    let t₀ := expenseB (c.index+3) B.fee scalarCoefficient tracePower
    let L := Central.Survey.ordinary main Q B
    let i := Central.Survey.costA (c.index+3) B.fee j₀
    let l := Central.Survey.costB (c.index+3) B.fee t₀
    let hl : Affine.Rate L i l := Central.Survey.ordinary_rate main Q B
    let Y := Affine.leaves main B L
    let hy : Affine.Priced Y (Affine.leafA (c.index+3) B.fee i)
      (Affine.leafB (c.index+3) B.fee l) := Affine.priced main B L hl
    let R : Chief.Access (width d w) (c.index+3) (c.index+3+ShortClass.degreePower)
      Chief.tablePower (40+Affine.leafA (c.index+3) B.fee i)
        (8+(80+Affine.leafB (c.index+3) B.fee l+1)) :=
      ⟨B,Chief.classified main (hd.trans (width_lower d w)) _,Affine.compile Y hy,
        Affine.tariff Y hy⟩
    let U := Chief.plain e (hd.trans (width_lower d w)) R
    let hu := Chief.correct e (hd.trans (width_lower d w)) R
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
  let p := c.index+3+ShortClass.degreePower
  obtain ⟨B,W,hW⟩ := cyclic h ports
  let j₀ := expenseA (c.index+3) B.fee scalarCoefficient tracePower
  let t₀ := expenseB (c.index+3) B.fee scalarCoefficient tracePower
  let i := Central.Survey.costA (c.index+3) B.fee j₀
  let l := Central.Survey.costB (c.index+3) B.fee t₀
  let j := 40+Affine.leafA (c.index+3) B.fee i
  let t := 8+(80+Affine.leafB (c.index+3) B.fee l+1)
  obtain ⟨D,V,α,β,γ,δ,_,H⟩ := fixed_calls h main ports B W hW k c w e a b m u
    (Chief.priceA p B.fee j e) (Chief.priceB p B.fee t e)
  refine ⟨B,W,D,V,α,β,γ,δ,hW,?_⟩
  intro d hd A ha hp
  let Q := service main cov pol B (width d w) (c.index+3) 1
  let L := Central.Survey.ordinary main Q B
  have hl : Affine.Rate L i l := Central.Survey.ordinary_rate main Q B
  let Y := Affine.leaves main B L
  have hy : Affine.Priced Y (Affine.leafA (c.index+3) B.fee i)
      (Affine.leafB (c.index+3) B.fee l) := Affine.priced main B L hl
  let R : Chief.Access (width d w) (c.index+3) (c.index+3+ShortClass.degreePower)
      Chief.tablePower (40+Affine.leafA (c.index+3) B.fee i)
        (8+(80+Affine.leafB (c.index+3) B.fee l+1)) :=
      ⟨B,Chief.classified main (hd.trans (width_lower d w)) _,Affine.compile Y hy,
        Affine.tariff Y hy⟩
  have ht := hd.trans (width_lower d w)
  exact H d hd A (Chief.plain e ht R) ha hp (Chief.correct e ht R) (Chief.priced e ht R)

end GI.LogSquared.Wide
end
