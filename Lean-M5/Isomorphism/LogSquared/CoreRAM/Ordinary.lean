import Isomorphism.LogSquared.CoreRAM.Charge
import Isomorphism.LogSquared.Top.Uniform

/-!
# Uniform threshold for the ordinary solver's actual selector

The program and threshold precede all rates for the other services.
The same threshold works for every ordinary input and either copy.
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

theorem ordinary (main : GI.CFSG) :
    ∃ (prog : ℕ → Program) (threshold : ℕ), ∀ (b : ℕ), threshold ≤ b →
    ∀ (r : GI.Tables.Rates) (a k f : ℕ) {d p u w v : ℕ} {j : Internal d} (R : Frame j)
      [Fact p.Prime] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
      {N : GI.Vector.Affine.Frame.{0,0} p Ω d}
      (A : Relative N u w v) (site : Site R Top.depth A) (x y : N.V),
      5 ≤ d → ∀ m (s : State), high m s → s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
        let q := query j A x y
        let D := Top.selector R main r Top.depth (Top.span Top.depth) a k f
          (le_refl (Cost.workFee j b))
        let choice := D.run N A site.bounds site.roots site.path
        let out := if q.trivial then true :: q.trivialReply else false :: Core.code q choice.test
        let cost := if q.trivial then Cost.workFee j b else choice.cost
        RunsTo (prog m) (s.set 0 (header d q.word)) (s.set 0 out) cost := by
  obtain ⟨prog,rate,h⟩ := charged main
  refine ⟨prog,rate Top.depth,?_⟩
  intro b hb r a k f d p u w v j R hp Ω hf he N A site x y hd
  exact h (Top.selector R main r Top.depth (Top.span Top.depth) a k f
    (le_refl (Cost.workFee j b))) A site x y hd hb

end GI.LogSquared.CoreRAM
end
