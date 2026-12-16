import Lean
import GITheory.FPT.Central
import GITheory.FPT.Estimates

/-!
# Independent expansion of the classification hypothesis

This is an identity check on the type of the premise. The group carriers and
the list of exceptional Cartan matrices are visible here. The last disjunct is
a quotient of a free group by the relators selected by one of the 26 names.
No order claim, choice of algorithm or numerical estimate occurs in the premise.
-/

namespace GI.Verification.Catalog

open Matrix
open scoped MatrixGroups

theorem expanded :
    GI.CFSG ↔
    ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
      ((∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Finite F), Nonempty (PSL(n+2,F) ≃* T)) ∨
       (∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Finite F),
          Nonempty ((symplecticGroup (Fin (n+1)) F ⧸
            Subgroup.center (symplecticGroup (Fin (n+1)) F)) ≃* T)) ∨
       (∃ (n : ℕ) (F : Type) (_ : Field F) (_ : StarRing F) (_ : Finite F),
          (∃ z : F, star z ≠ z) ∧ Nonempty ((specialUnitaryGroup (Fin n) F ⧸
            Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T)) ∨
       (∃ (F V : Type) (_ : Field F) (_ : AddCommGroup V) (_ : Module F V)
          (_ : Finite F) (_ : Finite V) (Q : QuadraticForm F V),
          Q.radical = ⊥ ∧ 3 ≤ Module.finrank F V ∧
            Nonempty ((Orthogonal.omegaGroup Q ⧸ Subgroup.center (Orthogonal.omegaGroup Q)) ≃* T))) ∨
      (∃ (F : Type) (_ : Field F) (_ : Finite F) (π : F ≃+* F),
          (∀ x, π (π x) = x^2) ∧ Nonempty (Suzuki.group π ≃* T)) ∨
      (∃ (m : ℕ) (F : Type) (_ : Field F) (_ : CharP F 3) (_ : Finite F),
          Nat.card F = 3^(2*m+1) ∧ Nonempty (Ree.group (iterateFrobeniusEquiv F 3 m) ≃* T)) ∨
      (∃ (m : ℕ) (F : Type) (_ : Field F) (_ : CharP F 2) (_ : Finite F),
          Nat.card F = 2^(2*m+1) ∧
          let H := Wilson.group (iterateFrobeniusEquiv F 2 (m+1))
          ∃ K : Subgroup (Wilson.Ambient F), ⁅H,H⁆ ≤ K ∧ K ≤ H ∧
          ∃ p : K →* T, Function.Surjective p ∧ p.ker ≤ Subgroup.center K) ∨
      (∃ (I M N : Type) (_ : Fintype I) (_ : AddCommGroup M) (_ : AddCommGroup N)
          (P : RootPairing I ℤ M N) (_ : P.IsReduced) (b : P.Base),
          (Geck.HasCartan b CartanMatrix.G₂ ∨ Geck.HasCartan b CartanMatrix.F₄ ∨
            Geck.HasCartan b (CartanMatrix.E 6) ∨ Geck.HasCartan b (CartanMatrix.E 7) ∨
            Geck.HasCartan b (CartanMatrix.E 8)) ∧
          ∃ (E : Type) (_ : Field E) (_ : Finite E) (p : Geck.group b E →* T),
            Function.Surjective p ∧ p.ker ≤ Subgroup.center (Geck.group b E)) ∨
      (∃ (I M N : Type) (_ : Fintype I) (_ : AddCommGroup M) (_ : AddCommGroup N)
          (P : RootPairing I ℤ M N) (_ : P.IsReduced) (b : P.Base) (D : Geck.Diagram b)
          (p : ℕ) (_ : Fact p.Prime) (m e : ℕ),
          0 < m ∧ ((Geck.HasCartan b (CartanMatrix.D 4) ∧ e = 3) ∨
            (Geck.HasCartan b (CartanMatrix.E 6) ∧ e = 2)) ∧
          ∃ K : Subgroup (D.standard p m e), commutator (D.standard p m e) ≤ K ∧
            ∃ q : K →* T, Function.Surjective q ∧ q.ker ≤ Subgroup.center K) ∨
      (∃ i : TauCeti.SporadicName, Nonempty (T ≃* PresentedGroup i.presentation.relatorSet)) :=
  Iff.rfl

end GI.Verification.Catalog

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`TauCeti).isPrefixOf name do continue
    modules := modules + 1
    for n in data.constNames do
      let some info := env.find? n | throwError "Missing declaration {n} in {name}"
      match info with
      | .axiomInfo _ => throwError "Imported postulate in {name}: {n}"
      | .thmInfo _ =>
        proofs := proofs + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "Unexpected logical dependency {ax} in {name}, theorem {n}"
      | _ => pure ()
  unless modules == 38 && proofs > 0 do throwError "Unexpected selection of {modules} modules"
  logInfo m!"Audited {proofs} theorems in {modules} Tau Ceti modules."

#print GI.CFSG
#print TauCeti.SporadicName
#print TauCeti.SporadicName.presentation
#print axioms GI.CFSG
#print axioms GI.Verification.Catalog.expanded
#print axioms GI.CFSG.Sporadic.generators
#print axioms GI.CFSG.sizeCase
#print axioms GI.CFSG.aut
#print axioms GI.CFSG.aut_of_le
#print axioms GI.CFSG.aut_power


#print axioms GI.CFSG.central_quotient
#print axioms GI.CFSG.central_quotient_iff
