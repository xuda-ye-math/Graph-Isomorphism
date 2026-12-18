import GITheory.Group.Classification.Bridge.Geck.Roots

/-!
# Permuting the simple roots

The catalogue permutes lattice coordinates. A simultaneous relabelling
of weights and coweights sends the distinguished pairs to the permuted
simple pairs and intertwines both kinds of reflection. It follows that
every root pair, with its coroot, is sent to a root pair. This argument
works integrally even when the simple coroots generate a proper
sublattice.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

variable {τ : Tag} (π : Equiv.Perm (Fin τ.rank))

def relabel : Lattice τ ≃ₗ[ℤ] Lattice τ := LinearEquiv.funCongrLeft ℤ ℤ π.symm

theorem relabel_apply (v : Lattice τ) : relabel π v = permLattice π v := rfl

theorem relabel_transpose (x y : Lattice τ) :
    relabel π x ⬝ᵥ y = x ⬝ᵥ relabel π.symm y := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp π]
  simp [relabel_apply, permLattice]

theorem relabel_simple (i : Fin τ.rank) :
    relabel π ((model τ).sRoot i) = (model τ).sRoot (π i) :=
  permLattice_single π i

variable {π} (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j)
include hπ

theorem relabel_cosimple (i : Fin τ.rank) :
    relabel π ((model τ).sCoroot i) = (model τ).sCoroot (π i) := by
  funext j
  obtain ⟨k, rfl⟩ := π.surjective j
  change τ.cartan i (π.symm (π k)) = τ.cartan (π i) (π k)
  rw [π.symm_apply_apply, hπ]

theorem relabel_reflect (i : Fin τ.rank) (v : Lattice τ) :
    relabel π ((model τ).reflection i v) = (model τ).reflection (π i) (relabel π v) := by
  rw [reflect_eq, reflect_eq, relabel_apply, relabel_apply, permLattice_reflect hπ]

theorem relabel_coreflect (i : Fin τ.rank) (v : Lattice τ) :
    relabel π ((model τ).coreflection i v) = (model τ).coreflection (π i) (relabel π v) := by
  have hp (j : Fin τ.rank) (y : Lattice τ) :
      (model τ).pairing ((model τ).sRoot j) y = y j := by
    change Pi.single j 1 ⬝ᵥ y = _
    simp
  rw [CartanMatrix.Realisation.coreflection_apply, CartanMatrix.Realisation.coreflection_apply,
    map_sub, map_smul, relabel_cosimple hπ, hp, hp]
  change _ = _ - v (π.symm (π i)) • _
  rw [π.symm_apply_apply]

private theorem relabel_weyl
    {w : (Lattice τ ≃ₗ[ℤ] Lattice τ) × (Lattice τ ≃ₗ[ℤ] Lattice τ)}
    (hw : w ∈ (model τ).weylGroup) {x y : Lattice τ}
    (h : (relabel π x, relabel π y) ∈ (model τ).idx) :
    (relabel π (w.1 x), relabel π (w.2 y)) ∈ (model τ).idx := by
  induction hw using CartanMatrix.Realisation.weylGroup.induction generalizing x y with
  | mem i =>
    change (relabel π ((model τ).reflection i x),
      relabel π ((model τ).coreflection i y)) ∈ (model τ).idx
    rw [relabel_reflect hπ, relabel_coreflect hπ]
    exact (model τ).apply_mem_idx ((model τ).mem_weyl (π i)) h
  | one => exact h
  | mul _ _ _ _ hu hv => exact hu (hv h)

theorem relabel_pair {p : Lattice τ × Lattice τ} (hp : p ∈ (model τ).idx) :
    (relabel π p.1, relabel π p.2) ∈ (model τ).idx := by
  obtain ⟨w, hw, i, rfl⟩ := hp
  apply relabel_weyl hπ hw
  rw [relabel_simple, relabel_cosimple hπ]
  exact (model τ).sPair_mem_idx (π i)

def relabelRoots : Equiv.Perm (Roots τ) where
  toFun j := ⟨_, relabel_pair hπ j.property⟩
  invFun j := ⟨_, relabel_pair (cartan_perm_symm hπ) j.property⟩
  left_inv j := Subtype.ext (Prod.ext ((relabel π).symm_apply_apply j.val.1)
    ((relabel π).symm_apply_apply j.val.2))
  right_inv j := Subtype.ext (Prod.ext ((relabel π).apply_symm_apply j.val.1)
    ((relabel π).apply_symm_apply j.val.2))

def automorphism : (datum τ).Aut where
  weightMap := relabel π
  coweightMap := relabel π.symm
  indexEquiv := relabelRoots hπ
  weight_coweight_transpose := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    exact relabel_transpose π x y
  root_weightMap := rfl
  coroot_coweightMap := rfl
  bijective_weightMap := (relabel π).bijective
  bijective_coweightMap := (relabel π.symm).bijective

theorem automorphism_node (i : Fin τ.rank) :
    (automorphism hπ).indexEquiv (node τ i) = node τ (π i) :=
  (datum τ).root.injective (relabel_simple π i)

theorem automorphism_support (j : Roots τ) :
    j ∈ (base τ).support ↔ (automorphism hπ).indexEquiv j ∈ (base τ).support := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (node τ).surjective ⟨j, h⟩
    have he : (node τ i).val = j := congrArg Subtype.val hi
    rw [← he, automorphism_node hπ]
    exact (node τ (π i)).property
  · intro h
    obtain ⟨i, hi⟩ := (node τ).surjective ⟨_, h⟩
    have he : (node τ (π.symm i)).val = j := by
      apply (automorphism hπ).indexEquiv.injective
      rw [automorphism_node hπ, π.apply_symm_apply]
      exact congrArg Subtype.val hi
    rw [← he]
    exact (node τ (π.symm i)).property

omit hπ in
def diagram (t : TwistTag) : Geck.Diagram (base t.tag) where
  d := automorphism t.cartan_perm
  support := automorphism_support t.cartan_perm

omit hπ in
theorem diagram_node (t : TwistTag) (i : Fin t.tag.rank) :
    (diagram t).base (node t.tag i) = node t.tag (t.perm i) :=
  Subtype.ext (automorphism_node t.cartan_perm i)

omit hπ in
theorem diagram_root (t : TwistTag) (j : Roots t.tag) :
    (datum t.tag).root ((diagram t).root j) = permLattice t.perm ((datum t.tag).root j) := rfl

end GI.Simple.GeckBridge
end
