import GITheory.Auxiliary.SingleExponential.Central.Signs
import Lean.Util.CollectAxioms

/-!
# Splitting a layer and lifting modulo central involutions

The subgroup complement belongs to the original group. In the extension
the only elements removed are those in the kernel whose square is one.
In particular the statement applies to a kernel with elements of order
four and also to one with no nontrivial involutions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialCentral

open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Forest
open Subgroup

variable {G : Type} [Group G] [Finite G]

private theorem peel [Nontrivial G] (h : Series G) :
    ∃ L : Layer G, 1024 ≤ L.n ∧ L.N.IsComplement' L.K ∧
      Series L.K ∧ Nat.card L.K < Nat.card G := by
  obtain ⟨L⟩ := Layer.exists_of_series h
  exact ⟨L,L.large,L.complement,L.series h,L.smaller⟩

variable {E : Type*} [Group E] (p : E →* G) (hp : Function.Surjective p)
    (hc : p.ker ≤ center E)

example (z : E) : z ∈ signs p hc ↔ p z = 1 ∧ z ^ 2 = 1 := Iff.rfl

example (z : E) (hz : z ^ 2 ≠ 1) : QuotientGroup.mk' (signs p hc) z ≠ 1 :=
  fun h => hz (((QuotientGroup.eq_one_iff z).mp h : z ∈ signs p hc).2)

include hp in
private theorem sectionOnQuotient (hs : Series G) :
    ∃! s : G →* E ⧸ signs p hc, (descent p hc).comp s = MonoidHom.id G :=
  unique_section p hp hc hs

example (h : ∀ z ∈ p.ker, z ^ 2 = 1 → z = 1) : signs p hc = ⊥ :=
  eq_bot_iff.mpr fun z hz => (mem_bot.mpr (h z (signs_le p hc hz) hz.2))

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``peel, ``sectionOnQuotient, ``Layer.transition_mem, ``Layer.complement,
      ``presentation, ``normalized, ``lift_alternating, ``lift_series, ``unique_section] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms peel
#print axioms unique_section

end GI.Verification.SingleExponentialCentral
