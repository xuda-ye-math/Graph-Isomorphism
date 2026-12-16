import GITheory.Group.Simple.Alternating.Support

/-!
# Tests of the active-letter computation

In degree four the half threshold is attained exactly and every letter
remains active. In degree five all triples of the full group suffice.
For a ten-letter point stabilizer the only active letter is the fixed one.
-/

namespace GI.SupportAudit

open Equiv GI.Simple.Support

private def all (n : ℕ) : Subgroup (alternatingGroup (Fin n)) := ⊤

private instance (n : ℕ) : DecidablePred (· ∈ all n) :=
  fun _ => isTrue (Subgroup.mem_top _)

private def fixed : Subgroup (alternatingGroup (Fin 10)) :=
  MulAction.stabilizer (alternatingGroup (Fin 10)) (0 : Fin 10)

private instance : DecidablePred (· ∈ fixed) := fun g =>
  inferInstanceAs (Decidable (g.val 0 = 0))

#guard active (all 0) == ∅
#guard active (all 4) == Finset.univ
#guard active (all 5) == ∅
#guard active fixed == {0}

theorem canonical {X : Type*} [Fintype X] [DecidableEq X]
    (U : Subgroup (alternatingGroup X)) [DecidablePred (· ∈ U)] :
    ∃ s : Finset X, s.card ≤ 20 * (1 + Nat.clog 2 U.index) ∧
      (∀ g : alternatingGroup X, (∀ i ∈ s, g.val i = i) → g ∈ U) ∧
      (∀ f : Perm X, U.map (MulAut.conjNormal f).toMonoidHom = U → s.map f.toEmbedding = s) :=
  ⟨active U,active_card U,fix_mem U,fun f he => equivariant U U f he⟩

end GI.SupportAudit

#print axioms GI.SupportAudit.canonical
