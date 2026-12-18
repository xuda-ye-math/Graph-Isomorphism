import GIReduce.Bound.Height.Pair.Drop

/-!
# Audit of the two upper requests

The paired reply is checked in the original group of correlated
pairs. In particular, the input condition is existential on one
common lift of both components.
-/

namespace GI.Verify.HeightUpper

open GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (h : F.Bundled B) (z : GeneratorCoset F.Fiber)

theorem first (r : (B.upperRequest h.full).Reply) (hr : (B.upperRequest h.full).Good r)
    (g : j.cover.group) :
    g ∈ (GeneratorCoset.interpret r).solutions ↔
      (∃ a ∈ j.left.solutions, B.cover.project a = B.cover.project g) ∧
      (∃ b ∈ j.right.solutions, B.cover.project b = B.cover.project g) := by
  rw [B.upper_exact _ r hr]
  rfl

theorem second (r : (F.pairedRequest B h.full h.inside z).Reply)
    (hr : (F.pairedRequest B h.full h.inside z).Good r) (p : F.Fiber) :
    p ∈ (GeneratorCoset.interpret (F.pairedRecover r)).solutions ↔
      (∃ a ∈ z.solutions, B.cover.project a.val.1 = B.cover.project p.val.1 ∧
        B.cover.project a.val.2 = B.cover.project p.val.2) ∧ p.val.1*p.val.2⁻¹ ∈ B.group := by
  rw [F.paired_exact B h.full h.inside z r hr]
  refine and_congr_left' (exists_congr fun a => and_congr_right' ?_)
  exact Prod.ext_iff

theorem balance :
    (F.pairedFrame B h z).topLog = F.topLog ∧
    (F.pairedFrame B h z).maxLog ≤ F.maxLog ∧
    (F.pairedRequest B h.full h.inside z).degree = 2*j.degree ∧
    (F.pairedRequest B h.full h.inside z).Compact ∧
    (F.pairedFrame B h z).kernelHeight = (F.upperFrame B h).kernelHeight :=
  ⟨F.paired_top B h z,F.paired_maxLog B h z,F.paired_degree B _ _ z,
    F.paired_compact B _ _ z,F.paired_height B h z⟩

theorem progress (ht : j.cover.denominator < F.kernel) :
    F.direct.kernelHeight < F.kernelHeight ∧ (F.paired z).kernelHeight < F.kernelHeight :=
  ⟨F.direct_drop ht,F.paired_drop z ht⟩

#print axioms first
#print axioms second
#print axioms balance
#print axioms progress

end GI.Verify.HeightUpper
