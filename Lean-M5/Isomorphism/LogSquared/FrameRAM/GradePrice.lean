import Isomorphism.LogSquared.FrameRAM.GradePlan
import Isomorphism.LogSquared.FrameRAM.GradeSize

/-! # Bound the sum of squared dimensions over the actual adaptive grade requests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet
open GI.Service Blocks.Operators Blocks.Sections
attribute [local instance] subModule subTower residue_normal
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) {x : b.Mark} (t : b.group) (u : Numbering x)

attribute [local instance] finiteSpace
variable {p : b.node.Model} (R : Model.Room p)

attribute [local instance] finiteImage

variable (x : b.Mark) (r : (numbering p x).Grades D w t)

theorem gradePrice :
    ∀ f, let ds := ((program D w t R x r).requests f).map (factory D w t R x r).dim
         FrameTree.Levels.squares ds ≤
           5*b.node.v.d^2*2^(∑ j ∈ b.B, 2*b.node.v.P.w j) ∧
           ∀ n ∈ ds, n ≤ b.node.v.d := by
  intro f
  exact Blocks.Operators.program_price b.lifts (b.node.inside b.B) b.marks x b.outside
    b.outside_ker ((numbering p x).lifts D w).pick ((numbering p x).pick D w)
    b.node.Z b.origin w.success.inside t (factory D w t R x r) f
    b.primeDimension b.price_exp.le

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
