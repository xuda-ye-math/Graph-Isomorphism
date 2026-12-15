import GIReduce.Abelian.Preliminary.Split.Decision

/-!
# Actual denominator lists for a split preliminary request

Each local restriction is recovered in the original top kernel. Clipping
and adjoining the invisible subgroup then gives the product on the
original chart. The joint and residual kernels feed the two tests.
-/

namespace GI.Abelian.Preliminary.Split.Batch

open GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} (B : Batch C)

def part (i : I) (l : List (B.row i).H) :=
  (B.row i).pull (C.view.restrict C.top.ker) C.kernel l

variable [DecidableEq I]

def residual := C.combine fun i => B.part i (B.row i).large

def action := C.combine fun i => B.part i (B.row i).centralizer

def centers := C.combine fun i => B.part i (B.row i).center

variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    (h : C.Valid q π e)

variable {B h} {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [Finite I]
    {E : ∀ i, Subgroup (J i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))

include a ha

theorem Valid.residual_eq :
    listGroup B.residual =
      (product π e (fun i => (E i).subgroupOf (R i))).comap q :=
  h.combine_eq _ fun i => (a i).residual _ C.kernel_generated (ha i)

variable (hle : ∀ i, E i ≤ R i)
include hle

theorem Valid.action_eq [(product π e (fun i => (E i).subgroupOf (R i))).Normal] :
    listGroup B.action =
      (joint π e (fun i => (E i).subgroupOf (R i))).ker.comap q := by
  rw [joint_product]
  exact h.combine_eq _ fun i => (a i).action _ C.kernel_generated (ha i) (hle i)

theorem Valid.centers_eq :
    listGroup B.centers =
      (product π e (Direct.centers (fun i => (E i).subgroupOf (R i)))).comap q :=
  h.combine_eq _ fun i => (a i).centers _ C.kernel_generated (ha i) (hle i)

end GI.Abelian.Preliminary.Split.Batch
