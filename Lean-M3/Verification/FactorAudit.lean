import GITheory.FPT.Estimates
import GITheory.FPT.Outer
import GITheory.FPT.Height
import GITheory.FPT.Vector
import GITheory.FPT.Volume
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Internal alternatives for perfect simple factors

The direct path requires the root data and the outer-action bound on
the same factor. The deductions use the internal alternatives without
invoking the named classification.
The independent entry point from the named classification has precisely
one argument. Both paths retain the existing price constants.
-/

namespace GI.Verification.FactorAudit

open GI.Simple GI.Height GI.Height.OuterBudget

example : GI.CFSG.Factors =
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      (NaturalAlternating T ∨ ClassicalFamily T ∨
        (ExceptionalModel T ∨
          (BoundedRoot.{0,0} T (52 ^ 2) ∧
            ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
              ∀ U : Subgroup (Outer T), At e U))) ∨
      ∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group)) := rfl

example : GI.CFSG → GI.CFSG.Factors := GI.CFSG.factors

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

omit [IsSimpleGroup T] [Group.IsPerfect T] in
example (hr : BoundedRoot.{0,0} T (52 ^ 2)) (hs : Group.IsSolvable (Outer T)) :
    GI.CFSG.ExceptionalFactor T :=
  Or.inr ⟨hr, Low.of_solvable hs⟩

example (f : GI.CFSG.Factors) (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 20282 :=
  f.aut_power ha

example (f : GI.CFSG.Factors) {d : ℕ} (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d ^ GI.CFSG.Scale.outerPower :=
  f.outer_order T d hd

example (f : GI.CFSG.Factors) : EstimatesAt GI.CFSG.Scale.floor := f.outer_estimates

example (f : GI.CFSG.Factors) {s : Scales} (hd : EmbedsSym s.d T)
    (ha : ¬ NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  f.vector_aut_clog_all hd ha

example (f : GI.CFSG.Factors) {d : ℕ} (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T) :
    volume T < GI.CFSG.Scale.factor ∨ volume T ≤ 512^2 * (Scales.mk d).r^2 :=
  f.volume_cases hd ho

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let targets := #[`GI.CFSG.Factors.sizeCase, `GI.CFSG.Factors.aut, `GI.CFSG.Factors.aut_power,
    `GI.CFSG.Factors.outer_order, `GI.CFSG.Factors.outer_estimates, `GI.CFSG.Factors.volume_cases,
    `GI.CFSG.Factors.vector_aut_clog_all]
  for t in targets.push `GI.CFSG.factors do
    for ax in ← collectAxioms t do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {t}"
  let forbidden := [`GI.CFSG, `GI.Simple.ExplicitClassification, `GI.Simple.OuterSolvable,
    `GI.CFSG.aut_of_le, `GI.CFSG.remaining_of_le,
    `GI.CFSG.Factors.aut_of_le, `GI.CFSG.Factors.remaining_of_le]
  let mut pending := targets
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then throwError "Unexpected input or shortcut {n}"
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`GITheory).isPrefixOf m do continue
    let some info := env.find? n | throwError "Missing declaration {n}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  for n in [`GI.CFSG.Factors, `GI.CFSG.ExceptionalFactor, `GI.Simple.BoundedRoot,
      `GI.Height.OuterBudget.Low, `GI.Simple.BoundedRoot.aut_power,
      `GI.Simple.BoundedRoot.outer, `GI.CFSG.Sporadic.aut_power] do
    unless seen.contains n do throwError "Missing dependency {n}"
  logInfo "Checked the internal factor deductions independently of the named classification."

end GI.Verification.FactorAudit
