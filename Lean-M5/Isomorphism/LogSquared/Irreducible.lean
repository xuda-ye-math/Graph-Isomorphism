import Isomorphism.LogSquared.Chief
import GIReduce.Bound.LogSquared.Affine.Compile

/-!
# Common projection with only irreducible affine leaves

The original degree controls the source of every affine leaf.
Both applications use the same adaptive selector and descent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window
open GI.RAM GI.RAM.LogSquaredWindow
open GI.LogSquared.Exact (arity)

theorem irreducible_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (ports : Stacks.Ports) (k : ℕ) (c : Rules)
    (w e a b m u i l : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program)
      (D : Direct (cutoff (params c w e).domains)) (leafCode : Program) (α β γ δ : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Solver c d w)
      (L : Affine.Irreducible (width d w) (c.index+3)),
    Correct A → Priced A a b m u → ∀ hl : Affine.Priced L i l,
    let R : Chief.Access (width d w) (c.index+3) (c.index+3+ShortClass.degreePower)
      Chief.tablePower (40+i) (8+(80+l+1)) := ⟨B,Chief.classified main
        (hd.trans (width_lower d w)) _,Affine.compile L hl,Affine.tariff L hl⟩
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
  obtain ⟨B,W,D,V,α,β,γ,δ,hW,H⟩ := chief_calls h main ports k c w e a b m u
    (40+i) (8+(80+l+1))
  exact ⟨B,W,D,V,α,β,γ,δ,hW,fun d hd A L ha hp hl =>
    H d hd A (Affine.compile L hl) ha hp (Affine.tariff L hl)⟩

end GI.LogSquared.Wide
end
