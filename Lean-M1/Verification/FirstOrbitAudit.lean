import GIMachine.First.Orbit.Run

/-!
# Independent checks of the paired breadth-first computation

The statement spells out the subgroup and the direction of the row
action. It tests uniqueness of a representative in the computed list
for every reachable row. The cost is the actual local trace cost.
-/

namespace GI.Verification.FirstOrbitAudit

open GraphIso GraphIso.Cost GI.RAM GI.RAM.First

theorem breadth_first {p x : ℕ} (i : Fin x)
    (ps : List (Equiv.Perm (Fin p) × Equiv.Perm (Fin x))) :
    ∃ (tr : Trace Signature.empty) (rs : List (Equiv.Perm (Fin p) × Equiv.Perm (Fin x))),
      Runs Ctx.empty.O (base.proc Ty.denote) (orbit p x i.val (columns ps)) (columns rs) tr ∧
      tr.localCost ≤ (16+p+x+ps.length)^5 ∧
      rs = Sift.orbitReps (RightAction.ofPerm (MonoidHom.snd _ _)) i ps ∧
      rs.length ≤ x ∧ (rs.map (fun g => g.2⁻¹ i)).Nodup ∧
      (∀ g ∈ rs, g ∈ Subgroup.closure {h | h ∈ ps}) ∧
      ∀ j : Fin x, (∃! g, g ∈ rs ∧ g.2⁻¹ i = j) ↔
        ∃ g ∈ Subgroup.closure {h | h ∈ ps}, g.2⁻¹ i = j := by
  obtain ⟨tr,hr,hc,_⟩ := orbit_short i ps
  rw [Trace.cost_empty] at hc
  have hl := Sift.orbitReps_length (action p x) i ps
  rw [Fintype.card_fin] at hl
  have hn : ((reps ps i).map fun g => g.2⁻¹ i).Nodup :=
    Sift.stages_nodup (action p x) i ps (Fintype.card (Fin x))
  have hi := Sift.orbitReps_inside (action p x) i ps
  refine ⟨tr,reps ps i,hr,hc,rfl,hl,hn,hi,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨g,⟨hg,he⟩,_⟩
    exact ⟨g,hi g hg,he⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (action p x) i ps (g := g) hg
    refine ⟨r,⟨hr,he⟩,?_⟩
    rintro s ⟨hs,hs'⟩
    exact List.inj_on_of_nodup_map hn hs hr (hs'.trans he.symm)

#print axioms GI.RAM.First.Orbit.multiply_run
#print axioms GI.RAM.First.Orbit.rightFold_run
#print axioms GI.RAM.First.Orbit.flat_run
#print axioms GI.RAM.First.Orbit.expand_run
#print axioms GI.RAM.First.Orbit.prune_run
#print axioms GI.RAM.First.Orbit.rounds_run
#print axioms GI.RAM.First.orbit_wf
#print axioms GI.RAM.First.orbit_short
#print axioms GI.RAM.First.orbit_run
#print axioms GI.Verification.FirstOrbitAudit.breadth_first

end GI.Verification.FirstOrbitAudit
