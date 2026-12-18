import GIMachine.First.Atom.General.Orbits

/-!
# Independent checks of the denominator orbit table

The expanded formula takes the permutation bytes and degree. Each
field of the output is a position in the deduplicated quotient list.
-/

namespace GI.Verification.DenominatorOrbitAudit

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.Formula

theorem membership (v : View) {T : Type} [Group T] (φ : v.G →* T)
    (t : List v.G) (ht : listGroup t = φ.ker) (i j : Fin v.n) :
    (∃ g ∈ φ.ker, v.D.ρ.act (v.e.symm i) g = v.e.symm j) ↔
      ∃ k : Fin (Sift.orbitReps v.D.ρ (v.e.symm i) t).length,
        (v.e (v.D.ρ.act (v.e.symm i) ((Sift.orbitReps v.D.ρ (v.e.symm i) t).get k))).val =
          j.val := by
  rw [← General.Orbits.same v φ t ht i j,General.Orbits.label,General.Orbits.label,Quotient.eq]
  rfl

theorem expanded {α : Type} {Γ : Context α} (v : α → View)
    {T : α → Type} [∀ a, Group (T a)]
    (φ : ∀ a, (v a).G →* T a) (t : ∀ a, List (v a).G)
    (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n))
    (hg : Word Γ (fun a => (Codec.permutation (v a).n).list.put ((t a).map
      ((v a).e.permCongrHom.toMonoidHom.comp (v a).D.ρ.toPerm)))) :
    Num Γ (fun a => Fintype.card (Quotient ((v a).D.orbits (φ a) (t a) (ht a)).r)) ∧
    Word Γ (fun a => fields ((v a).D.points.map fun y =>
      ((v a).D.points.map (Quotient.mk ((v a).D.orbits (φ a) (t a) (ht a)).r)).dedup.idxOf
        (Quotient.mk _ y))) :=
  General.Orbits.compute v φ t ht hn hg

#print axioms General.Orbits.at_zero
#print axioms General.Orbits.at_succ
#print axioms General.Orbits.count
#print axioms General.Orbits.rank
#print axioms General.Orbits.witness
#print axioms General.Orbits.class_list
#print axioms General.Orbits.same
#print axioms General.Orbits.equal
#print axioms General.Orbits.later
#print axioms General.Orbits.retained
#print axioms General.Orbits.classes
#print axioms General.Orbits.index
#print axioms General.Orbits.compute
#print axioms membership
#print axioms expanded

end GI.Verification.DenominatorOrbitAudit
