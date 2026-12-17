import Isomorphism.Enumeration.OfCFSG
import Isomorphism.Enumeration.Evaluator
import GITheory.FPT.Blueprint

/-!
# The three classification results used by graph isomorphism

The catalogue covers finite simple groups. A separate isomorphism identifies
the native sporadic models with the presentations used in our local proof.
Schreier supplies solvability of the automorphism group modulo conjugations.
None of these inputs contains a graph algorithm, a complexity bound or a
degree-dependent choice. The integration entry point consumes the three named results of the
full classification build.
-/

namespace GI

open _root_.CFSG.Blueprint

/-- Install the classification results before choosing a machine. -/
theorem enumeration_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    UniformEnumerationGI :=
  enumeration_of_factors (CFSG.factors_of_catalogue exhaustive sporadic schreier)

/-- Normalize the cost even at degree zero. The exponents precede all inputs. -/
theorem enumeration_explicit_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) :=
  (enumeration_of_catalogue exhaustive sporadic schreier).normalized

open EnumerationEvaluator

/-- Equivalently, read the two adjacency lists in the initial register and
return a permutation or a negative answer in register one. -/
theorem enumeration_run_of_catalogue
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
        let limit := 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) :=
  evaluator_iff.mp (enumeration_explicit_of_catalogue exhaustive sporadic schreier)

/-- The two catalogue applications also have a common program. -/
theorem enumeration_joint_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  (enumeration_of_catalogue exhaustive sporadic schreier).joint

end GI
