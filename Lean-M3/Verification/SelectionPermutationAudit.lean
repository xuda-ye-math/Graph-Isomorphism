import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Normalizer

/-!
# Audit of permutations and quotient transport in a traced selection

The permutation statement specifies uniqueness by conjugation of
actual subgroups. The transport checks use elements of those subgroups
and the original simple quotient maps.
-/

namespace GI.Verify.SelectionPermutation

open GI.Vector.Affine GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B)

theorem unique :
    ∃! f : N.G →* Equiv.Perm z.family.I, ∀ g i,
      z.family.U (f g i) = (z.family.U i).map (MulAut.conj g).toMonoidHom :=
  ⟨z.π,z.U_π,z.π_unique⟩

theorem direction (g : N.G) (i : z.family.I) (u : N.G) :
    g * u * g⁻¹ ∈ z.family.U (z.π g i) ↔ u ∈ z.family.U i := by
  rw [z.mem_π]
  rw [show g⁻¹ * (g * u * g⁻¹) * g = u by group]

theorem transport (g : N.G) (i : z.family.I) :
    ∃ e : z.family.T i ≃* z.family.T (z.π g i), ∀ u : z.family.U i,
      ∃ v : z.family.U (z.π g i), v.val = g * u.val * g⁻¹ ∧
        e ((z.family.slot i).π u) = (z.family.slot (z.π g i)).π v :=
  ⟨z.factorEquiv g i,fun u => ⟨z.slotEquiv g i u,rfl,z.factorEquiv_apply g i u⟩⟩

theorem stabilizer (i : z.family.I) :
    (RightAction.ofPerm z.π).stabilizer i =
      Subgroup.normalizer (z.family.U i : Set N.G) :=
  z.slotStabilizer_eq i

theorem projection (i : z.family.I) :
    ∃ f : (RightAction.ofPerm z.π).stabilizer i →* MulAut (z.family.T i),
      (∀ t : z.family.T i, MulAut.conj t ∈ f.range) ∧
      (∀ g, f g = 1 ↔ ∀ u : z.family.U i,
        g.val * u.val * g.val⁻¹ * u.val⁻¹ ∈ N.Scalars) :=
  ⟨z.localAut i,fun t => z.inner_le_localAut i ⟨t,rfl⟩,z.localAut_iff i⟩

#print axioms unique
#print axioms direction
#print axioms transport
#print axioms stabilizer
#print axioms projection

end GI.Verify.SelectionPermutation
