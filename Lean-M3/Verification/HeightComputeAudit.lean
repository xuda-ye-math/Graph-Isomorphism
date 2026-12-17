import GIReduce.Bound.Height.Compute

/-!
# Independent checks of effective height

Both the filtration and the terminal witness are quantified over
arbitrary permutation quotients. In particular the cover and its
denoted group have no bound on their simple factors. These checks
are separate from subgroup monotonicity of the height classes.
-/

namespace GI.Verify.HeightCompute

open GI.Height GI.Height.Compute

variable {G H X : Type} [Group G] [Group H] [Finite H] [Fintype X] [DecidableEq X]
    [DecidableEq G] (D : Service.Domain G X) (s : List G) (hs : listGroup s = ⊤)

theorem recognizes [IsSimpleGroup G] [Group.IsPerfect G] (v : ℕ) :
    Detect.recognize D s hs = some v ↔
      9 ≤ v ∧ Nonempty (G ≃* alternatingGroup (Fin v)) :=
  Detect.recognize_iff D s hs

theorem represented (p : G →* H) (hp : Function.Surjective p)
    (k : List G) (hk : listGroup k = p.ker) :
    let t := compute D s hs p hp k hk
    t.levels = height H ∧ t.levels ≤ 256 * multiplier * Fintype.card X ∧
      ∀ i, (t.level i).gens.length ≤ Fintype.card X ^ 2 ∧
        listGroup (t.level i).gens = (residual i H).comap p ∧
        listGroup ((t.level i).gens.map p) = residual i H := by
  let t := compute D s hs p hp k hk
  exact ⟨t.exact_height,t.exact_height.le.trans (Run.fuel hp D),fun i =>
    ⟨(t.level i).short,t.generators i,t.images hp i⟩⟩

variable {n : ℕ} (c : GI.Cover (Fin n))

theorem full (i : ℕ) :
    c.denominator ≤ listGroup ((cover c).level i).gens ∧
    (((cover c).level i).gens.length ≤ n ^ 2) ∧
    (listGroup ((cover c).level i).gens = c.denominator ↔ height c.denote ≤ i) := by
  rw [Compute.exact]
  refine ⟨c.ker_project.ge.trans (c.project.ker_le_comap _),Compute.short _ _,?_⟩
  rw [← residual.ends]
  constructor
  · intro h
    exact (Subgroup.map_comap_eq_self_of_surjective c.project_surjective _).symm.trans
      ((Subgroup.map_eq_bot_iff _).mpr (h.le.trans c.ker_project.ge))
  intro h
  rw [h]
  exact c.ker_project

theorem witness [Nontrivial c.denote] :
    let t := cover c
    let F := t.witness.group.map c.project
    let _ : F.Normal := t.witness.normal.map _ c.project_surjective
    F.Characteristic ∧ F ≠ ⊥ ∧ Witness (t.levels - 1) F ∧ height (c.denote ⧸ F) < t.levels :=
  (cover c).strong c.project_surjective

#print axioms GI.Height.Compute.cover
#print axioms recognizes
#print axioms represented
#print axioms full
#print axioms witness

end GI.Verify.HeightCompute

