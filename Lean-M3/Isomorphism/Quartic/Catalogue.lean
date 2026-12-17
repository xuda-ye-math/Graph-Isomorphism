import Isomorphism.Quartic.OfCFSG
import Isomorphism.Quartic.Evaluator
import GITheory.FPT.Blueprint

/-!
# The three classification results used by graph isomorphism

The catalogue covers finite simple groups. A separate isomorphism identifies
the native sporadic models with the presentations used in our local proof.
Schreier supplies solvability of the automorphism group modulo conjugations.
None of these inputs contains a graph algorithm, a complexity bound or a
degree-dependent choice. The full classification build supplies all three
proofs at once.
-/

namespace GI

open _root_.CFSG.Blueprint

/-- Install the classification results before choosing a machine. -/
theorem quartic_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    UniformQuarticGI :=
  quartic_of_factors (CFSG.factors_of_catalogue exhaustive sporadic schreier)

/-- Normalize the cost even at degree zero. The exponents precede all inputs. -/
theorem quartic_explicit_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b) :=
  (quartic_of_catalogue exhaustive sporadic schreier).normalized

open QuarticEvaluator

/-- Equivalently, read the two adjacency lists in the initial register and
return a permutation or a negative answer in register one. -/
theorem quartic_run_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d ^ 4) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) :=
  evaluator_iff.mp (quartic_explicit_of_catalogue exhaustive sporadic schreier)

end GI
