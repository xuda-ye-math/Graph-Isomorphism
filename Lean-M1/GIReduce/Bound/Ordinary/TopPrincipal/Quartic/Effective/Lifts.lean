import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.AmbientPlane
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.SelectLift

/-!
# Ordered elementary projectors from a spanning algebra

The only lifts in the input are group representatives of elements of
the chief section. Solve the intertwining equations on its ambient
algebra and feed their first nonzero solutions to the spectral program.
The two bounds count elimination and splitting separately.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame GI.ChiefStep Isotropic
open ChiefSection.Action

variable {K G U X R : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal] [Fintype (sectionGroup L H)]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    (A : ChiefSection.Action ρ L H f) (h : ChiefStep L H) (hf : Function.Injective f)
    {r : ℕ} [Fact r.Prime] (B : Isotropic.Chief A.τ r)
    [Fintype R] [DecidableEq R] (b : Basis R K U)
    (d : List (End K U)) (hd : rowSpan K d = f.range.toSubmodule)
    (c : Coordinates K (End K U)) (reps : sectionGroup L H → H)
    (hr : ∀ i, ChiefSection.project L H (reps i) = i)
    (xs : List (sectionGroup L H)) (hx : Listing xs) (ys : List R) (hy : Listing ys)
    [DecidableEq K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (fields : Coordinates (ZMod p) K)

include h hf B hd hr hx hy in
theorem ordered_lifts :
    let Q := fun i => LinearMap.toMatrixAlgEquiv b (selected ρ (reps i).val d c)
    (∀ i, RowProgram.units (solveLift ρ (reps i).val d c) ≤
      (5*d.length+3)*(d.length*c.tests.length) + (7*d.length+3)*c.tests.length) ∧
    ∃ (span : rowSpan K ((xs ×ˢ xs).map (item (family ys r Q))) = ⊤)
      (comm : (Set.range (family ys r Q)).Pairwise Commute),
    let q := split (family ys r Q) (xs ×ˢ xs) ((ys ×ˢ ys) ×ˢ (ys ×ˢ ys))
      hy.prod.prod span fields comm
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    (∃ (W : LineBasis (projectiveFour A.σ)) (e : Fin ans.length ≃ W.I),
      ∀ i, ans.get i = LinearMap.toMatrixAlgEquiv (fourBasis b)
        (FourthPower.onFourth f (Units.matrix W.b (e i) (e i)))) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (finrank K X ^ 4 * fields.gens.length) (finrank K U ^ 8 * fields.tests.length) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  refine ⟨fun i => cost ρ _ d c,chief_ambient A h hf B b _ ?_ xs hx ys hy fields⟩
  intro i
  have q := selected_spec ρ (reps i).val d c (A.has_solution hf (reps i).val d hd)
  obtain ⟨a,ha⟩ := A.projected_solution hf d hd (reps i) _ q.1 q.2
  rw [hr] at ha
  exact ⟨a,congrArg (LinearMap.toMatrixAlgEquiv b) ha⟩

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
