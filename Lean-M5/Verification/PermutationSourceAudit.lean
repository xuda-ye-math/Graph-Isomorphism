import GITheory.Vector.Source.Permutation.Products
import GITheory.Vector.Source.Permutation.LayerLog

/-!
# Composition factors on permutation domains

The tests use arbitrary composition chains, including repeated
nonabelian factors. The normal-layer calculation takes isomorphisms of
the actual group quotients, with no hypothesis on the list of
minimum indices or their multiplicities.
-/

namespace GI.Verification.PermutationSourceAudit

open GI.Vector.Source.Permutation GI.Simple

theorem chain_step {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    [IsSimpleGroup (G ⧸ K)] (d : CompositionChain K) :
    (IsMulCommutative (G ⧸ K) → (CompositionChain.step K d).minIndices = d.minIndices) ∧
    (¬ IsMulCommutative (G ⧸ K) →
      (CompositionChain.step K d).minIndices = d.minIndices + {minIndex (G ⧸ K)}) := by
  rw [CompositionChain.minIndices]
  split <;> simp_all

theorem arbitrary_chains {u : ℕ} (R : Subgroup (Equiv.Perm (Fin u)))
    (d e : CompositionChain R) :
    d.minIndices = e.minIndices ∧
    (d.minIndices.map (Nat.clog 2)).sum ≤ 256 * (u-1) ∧
    d.minIndices.prod ≤ 2 ^ (256 * (u-1)) ∧
    (d.minIndices.map (fun m : ℕ => Real.logb 2 m)).sum ≤ 256 * ((u-1 : ℕ) : ℝ) := by
  rw [indices.chain,indices.chain]
  exact ⟨rfl,by simpa only [Nat.card_fin] using bits_le R,
    by simpa only [Nat.card_fin] using product_le R,
    by simpa only [Nat.card_fin] using log_le R⟩

theorem repeated {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) (m : ℕ) (d : CompositionChain (Fin m → T)) :
    d.minIndices = Multiset.replicate m (minIndex T) := by
  rw [indices.chain,indices.fin_power,indices.simple hn,Multiset.nsmul_singleton]

theorem solvable_kernel {G : Type} [Group G] [Finite G] {u : ℕ}
    (p : G →* Equiv.Perm (Fin u)) [Group.IsSolvable p.ker] (d : CompositionChain G) :
    d.minIndices.prod ≤ 2 ^ (256 * (u-1)) := by
  rw [indices.chain]
  simpa only [Nat.card_fin] using product_solvable_kernel p

/-- Explicit power layers and a product of the selected copies suffice. -/
theorem unselected {G : Type} [Group G] [Finite G] {u : ℕ}
    (N : ℕ → Subgroup G) [∀ i, (N i).Normal] (hm : Monotone N)
    (A S : Finset ℕ) (hS : S ⊆ A)
    (T : ℕ → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)] (r : ℕ → ℕ)
    (hs : ∀ i ∈ A, IsSimpleGroup (T i)) (hn : ∀ i ∈ A, ¬ IsMulCommutative (T i))
    (hl : ∀ i ∈ A, Nonempty ((N (i+1) ⧸ (N i).subgroupOf (N (i+1))) ≃* (Fin (r i) → T i)))
    (D : Subgroup G) [D.Normal] (e : D ≃* ∀ i : S, Fin (r i.val) → T i.val)
    (p : G ⧸ D →* Equiv.Perm (Fin u)) [Group.IsSolvable p.ker] :
    (∑ i ∈ A \ S, r i * Nat.clog 2 (minIndex (T i)) ≤ 256 * (u-1)) ∧
    (∏ i ∈ A \ S, minIndex (T i) ^ r i ≤ 2 ^ (256 * (u-1))) ∧
    ∑ i ∈ A \ S, (r i : ℝ) * Real.logb 2 (minIndex (T i)) ≤ 256 * ((u-1 : ℕ) : ℝ) := by
  have hD := indices.selected S T r e (fun i hi => hs i (hS hi)) (fun i hi => hn i (hS hi))
  have hA : ∑ i ∈ A, r i • ({minIndex (T i)} : Multiset ℕ) ≤ indices G := by
    apply submultiset_layers N hm
    intro i hi
    have := hs i hi
    obtain ⟨f⟩ := hl i hi
    rw [indices.congr f,indices.fin_power,indices.simple (hn i hi)]
  simpa only [Nat.card_fin] using skipped D p hS r (fun i => minIndex (T i)) hD.le hA

#print axioms chain_step
#print axioms arbitrary_chains
#print axioms repeated
#print axioms solvable_kernel
#print axioms unselected
#print axioms GI.Vector.Source.Permutation.permutation
#print axioms GI.Vector.Source.Permutation.bits_le_mass
#print axioms GI.Vector.Source.Permutation.indices.pi
#print axioms GI.Vector.Source.Permutation.indices.chain
#print axioms GI.Vector.Source.Permutation.submultiset_layers
#print axioms GI.Vector.Source.Permutation.skipped
#print axioms GI.Simple.clog_minIndex_le_log_card

end GI.Verification.PermutationSourceAudit
