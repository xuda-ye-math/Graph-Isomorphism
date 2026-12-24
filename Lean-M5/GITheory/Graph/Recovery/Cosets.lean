import GITheory.Graph.Recovery.Chain

/-!
# All matches from the witness and either generator list

Composition acts on the rightmost argument first. With a witness p from
G to H the same set is p Aut(G) and Aut(H) p.
-/

namespace GI.Recovery

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
    {p : Equiv.Perm (Fin n)} {l r : List (Equiv.Perm (Fin n))}

theorem source_coset (h : FullCorrect G H (some p,l,r)) (q : Equiv.Perm (Fin n)) :
    Correct G H (some q) ↔ ∃ a ∈ Subgroup.closure {g | g ∈ l}, q = p * a := by
  constructor
  · intro hq
    refine ⟨p⁻¹*q,(h.2.1.2 _).mpr ?_,by simp⟩
    intro i j
    exact (hq i j).trans (by simpa using (h.1 ((p⁻¹*q) i) ((p⁻¹*q) j)).symm)
  · rintro ⟨a,ha,rfl⟩ i j
    exact ((h.2.1.2 a).mp ha i j).trans (h.1 _ _)

theorem target_coset (h : FullCorrect G H (some p,l,r)) (q : Equiv.Perm (Fin n)) :
    Correct G H (some q) ↔ ∃ a ∈ Subgroup.closure {g | g ∈ r}, q = a * p := by
  constructor
  · intro hq
    refine ⟨q*p⁻¹,(h.2.2.2 _).mpr ?_,by simp⟩
    intro i j
    simpa using (h.1 (p⁻¹ i) (p⁻¹ j)).symm.trans (hq _ _)
  · rintro ⟨a,ha,rfl⟩ i j
    exact (h.1 i j).trans ((h.2.2.2 a).mp ha _ _)

end GI.Recovery
