import Isomorphism.LogSquared.Wide
import GIReduce.Bound.LogSquared.Chief.Projection
import GIReduce.Bound.LogSquared.Chief.Build

/-!
# The common projection route for faithful and explicit transport

Both programs are chosen before the degree, the presentation or
the structural witnesses. The same binary string program handles
the cyclic sweep and the compact perfect layers. Local reserves
and the remaining affine premise are explicit. The classification
supplies compact perfect-layer actions on every folded cover.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window
open GI.RAM GI.RAM.LogSquaredWindow
open GI.LogSquared.Exact (arity)

theorem chief_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (ports : Stacks.Ports) (k : ℕ) (c : Rules)
    (w e a b m u i l : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program)
      (D : Direct (cutoff (params c w e).domains)) (leafCode : Program) (α β γ δ : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Solver c d w)
      (L : Chief.Transport (width d w) (c.index+3)),
    Correct A → Priced A a b m u → ∀ hl : Chief.Tariff L i l,
    let R : Chief.Access (width d w) (c.index+3) (c.index+3+ShortClass.degreePower)
      Chief.tablePower i l := ⟨B,Chief.classified main (hd.trans (width_lower d w)) _,L,hl⟩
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
  obtain ⟨D,V,α,β,γ,δ,_,H⟩ := fixed_calls h main ports B W hW k c w e a b m u
    (Chief.priceA p B.fee i e) (Chief.priceB p B.fee l e)
  refine ⟨B,W,D,V,α,β,γ,δ,hW,?_⟩
  intro d hd A L ha hp hl
  let R : Chief.Access (width d w) (c.index+3) (c.index+3+ShortClass.degreePower)
      Chief.tablePower i l := ⟨B,Chief.classified main (hd.trans (width_lower d w)) _,L,hl⟩
  have ht := hd.trans (width_lower d w)
  exact H d hd A (Chief.plain e ht R) ha hp (Chief.correct e ht R) (Chief.priced e ht R)

end GI.LogSquared.Wide
end
