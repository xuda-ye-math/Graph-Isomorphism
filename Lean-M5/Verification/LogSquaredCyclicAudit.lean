import GIMachine.Window.LogSquared.Plain

/-!
# Prime-step refinement, including empty cosets and large prime indices

This audit separates the charged binary comparison from the enclosing
sweep. The plain-quotient algorithm and the string provider are visible.
-/

set_option autoImplicit false

namespace GI.Verification.LogSquaredCyclic
open GI.Faithful GI.LogSquared.Cyclic

theorem singleton {d p : ℕ} (J : TopBase d) (m : ℕ) (hp : p.Prime) (h : d < p) :
    Nat.card (layer J m p) = 1 := by
  rcases (Nat.dvd_prime hp).mp (divides J m p) with he|he
  · exact he
  have hu := order J m p hp
  have := hp.two_le
  omega

theorem on_failure {d : ℕ} (t : TopQuestion d) (B : Block) (h : t.plain.Exact none) :
    finish t B h = none := by
  have he : (finalPairs t B h).answer = none := by
    cases hz : (finalPairs t B h).answer with
    | none => rfl
    | some a =>
      have hy := ((sweep t B h t.J.degree).exact_pairs a.rep).mp (by
        change a.rep ∈ FiniteAlgebra.Transport.answers (finalPairs t B h).answer
        rw [hz]
        exact mem_rightSet_self _ _)
      have hx := (t.recover_exact h).symm
      have hm : a.rep ∈ FiniteAlgebra.Transport.answers (t.recover none).answer := by
        rw [← hx]
        exact ⟨hy.1,hy.2.1,hy.2.2 1 (by decide) (by omega)⟩
      exact hm.elim
  unfold finish TopQuestion.finishPairs
  rw [he]
  rfl

#print GI.LogSquared.Cyclic.Plain
#print GI.LogSquared.Cyclic.Plain.extend
#print GI.RAM.LogSquaredWindow.OnLayer
#check GI.RAM.LogSquaredWindow.plain
#print axioms GI.LogSquared.Cyclic.order
#print axioms GI.LogSquared.Cyclic.preserves
#print axioms GI.LogSquared.Cyclic.count_le
#print axioms GI.LogSquared.Cyclic.rounds_le
#print axioms GI.LogSquared.Filter.correct
#print axioms GI.LogSquared.Cyclic.exact_result
#print axioms GI.LogSquared.Cyclic.full_pairs
#print axioms GI.LogSquared.Cyclic.visits
#print axioms GI.LogSquared.Cyclic.short_stage
#print axioms GI.LogSquared.Cyclic.Plain.correct
#print axioms GI.LogSquared.Cyclic.Plain.priced
#print axioms GI.Faithful.Window.HJ.Strings.quadraticPacket
#print axioms GI.RAM.LogSquaredWindow.plain
#print axioms singleton
#print axioms on_failure

end GI.Verification.LogSquaredCyclic
