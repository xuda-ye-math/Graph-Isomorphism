import GIReduce.Bound.Ordinary.Canonical.Restore

/-!
# Independent checks of the split paired sifter

The first check uses only a listed graph, with an arbitrary extra
list of corrections on the left. The next checks apply the concrete
sifting function and register installation at both ordinary entries.
-/

namespace GI.Verify.SplitLift

open GI.Faithful GI.Faithful.Ordinary

example {G H X Y : Type*} [Group G] [Group H] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ρ : RightAction G X) (σ : RightAction H Y)
    (xs : List X) (ys : List Y) (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hρ : Function.Injective ρ.toPerm) (hσ : Function.Injective σ.toPerm)
    (f : H →* G) (s : List H) (corrections : List G) (y : H) (hg : y ∈ listGroup s) :
    Paired.lift ρ σ xs ys (s.map (fun a => (f a,a)) ++ corrections.map (fun r => (r,1))) y =
      f y := by
  apply Paired.lift_eq_of_split ρ σ xs ys hx hy hρ hσ
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact Or.inl rfl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr rfl
  rw [listGroup_append]
  apply Subgroup.mem_sup_left
  change (f y,y) ∈ listGroup (s.map (f.prod (MonoidHom.id H)))
  rw [listGroup_map]
  exact ⟨y,hg,rfl⟩

variable {d : ℕ} (j : Internal d)

example (i : Fin (whole j).m) (k : (whole j).kernel) :
    Paired.lift (whole j).heightDomain.ρ (whole j).heightDomain.ρ
      (whole j).heightDomain.points (whole j).heightDomain.points ((whole j).lookup i) k = k :=
  whole_register_lift j i k

example : (whole j).install (whole j).register = whole j := whole_normalized j

example {x : Input d} {p : Bound.Monomial} (t : Terminal x p) :
    t.frame.install t.frame.register = t.frame :=
  t.frame.install_eq_of_project_injective t.frame.register
    (fun _ _ h => Subtype.ext (t.inj h))

#print axioms Paired.Split.graph_stage
#print axioms Paired.Split.stabilizer_split
#print axioms Paired.Split.missing_split
#print axioms Paired.Split.repair_split
#print axioms Paired.Split.strong_split
#print axioms Paired.lift_eq_of_split
#print axioms Frame.register_lift_eq_of_hom
#print axioms Frame.install_eq_of_project_injective
#print axioms whole_register_lift
#print axioms whole_normalized

end GI.Verify.SplitLift
