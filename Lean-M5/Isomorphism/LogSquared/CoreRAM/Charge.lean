import Isomorphism.LogSquared.CoreRAM.Floor
import Isomorphism.LogSquared.CoreRAM.Descend

/-!
# Charging the executed block to the actual decision

One program handles every exponent and both outcomes. Increasing the
ordinary service exponent to its threshold covers the whole zero case.
For nonzero vectors the same allowance is present in the decision charge.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.LogSquared.Wide
open GI.Quartic.Large.Linear.Jobs

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.RAM GI.RAM.First GI.Quartic.Large.Linear.Jobs.VectorRAM
open Wide.Track
open scoped _root_.Classical

theorem charged (main : GI.CFSG) :
    ∃ (prog : ℕ → Program) (rate : ℕ → ℕ),
    ∀ {d e b p u w v budget : ℕ} {j : Internal d} {R : Frame j}
      [Fact p.Prime] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
      {N : GI.Vector.Affine.Frame.{0,0} p Ω d}
      (D : Wide.CoreSearch.Installed R e (Cost.workFee j b) budget)
      (A : Relative N u w v) (site : Site R e A) (x y : N.V),
      5 ≤ d → rate e ≤ b →
      ∀ k (s : State), high k s → s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
        let q := query j A x y
        let choice := D.run N A site.bounds site.roots site.path
        let out := if q.trivial then true :: q.trivialReply else false :: Core.code q choice.test
        let cost := if q.trivial then Cost.workFee j b else choice.cost
        RunsTo (prog k) (s.set 0 (header d q.word)) (s.set 0 out) cost := by
  obtain ⟨prog,rate,run⟩ := uniform main
  refine ⟨prog,rate,?_⟩
  intro d e b p u w v budget j R hp Ω hf he N D A site x y hd hb k s hs h₂ h₃ h₄
  let q := query j A x y
  have h := run j q hd rfl (fun _ => site.distinct)
    (fits main A site.bounds site.roots site.path x y) k s hs h₂ h₃ h₄
  have hfee : Cost.workFee j (rate e) ≤ Cost.workFee j b := Cost.embed hb hb
  have eq := D.exact N A site.bounds site.roots site.path
  dsimp only
  rw [eq.1,eq.2]
  apply h.mono
  split
  · exact hfee
  · exact hfee.trans (Wide.CoreSearch.choice_floor A _)

end GI.LogSquared.CoreRAM
end
