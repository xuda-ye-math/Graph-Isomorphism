import GITheory.Group.Symplectic.Remaining
import GITheory.Group.Symplectic.RankOne
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# Independent tests of the symplectic estimates

Use the actual standard matrix group and a faithful action on an
arbitrary finite domain. Recover the linear rank-one case via matrix
equivalence. Instantiate it over the field of order five, where
simplicity is proved by the Iwasawa criterion in Mathlib, and check
the sign of the form in characteristics two and five.
-/

namespace GI.Verification.SymplecticAudit

open Matrix
open scoped MatrixGroups

universe u
variable {F : Type u} {X : Type*} [Field F] [Finite F] [Finite X]

abbrev PSp (n : ℕ) (F : Type*) [Field F] :=
  symplecticGroup (Fin n) F ⧸ Subgroup.center (symplecticGroup (Fin n) F)

theorem action {n : ℕ} (hn : 0 < n) [IsSimpleGroup (PSp n F)]
    (p : PSp n F →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card (PSp n F) ≤ (Scales.mk (Nat.card X)).P ^ 16 ∧
      Nat.card (MulAut (PSp n F)) ≤ (Scales.mk (Nat.card X)).P ^ 64 ∧
      ∃ s : List (PSp n F), s.length = 4 ∧ Subgroup.closure {x | x ∈ s} = ⊤ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : Simple.ProjectiveSymplectic.{u,u} (PSp (m+1) F) :=
    ⟨m,F,inferInstance,inferInstance,⟨MulEquiv.refl _⟩⟩
  let w := (Finite.equivFin X).permCongrHom
  have he : EmbedsSym (Nat.card X) (PSp (m+1) F) :=
    ⟨w.toMonoidHom.comp p,w.injective.comp hp⟩
  obtain ⟨s,hs,hl⟩ := h.four
  exact ⟨h.small he,h.small_aut he,s,hl,hs⟩

theorem rank_one (hF : 4 ≤ Nat.card F) (p : PSL(2,F) →* Equiv.Perm X)
    (hp : Function.Injective p) :
    Nat.card (MulAut PSL(2,F)) ≤ (Scales.mk (Nat.card X)).P ^ 64 ∧
      ∃ s : List PSL(2,F), s.length = 4 ∧ Subgroup.closure {x | x ∈ s} = ⊤ := by
  let _ := ProjectiveSpecialLinearGroup.rank_two_simple hF
  have hs : Simple.ProjectiveSymplectic.{u,u} PSL(2,F) :=
    ⟨0,F,inferInstance,inferInstance,⟨(Symplectic.rankOneProjective F).symm⟩⟩
  let w := (Finite.equivFin X).permCongrHom
  obtain ⟨s,hs',hl⟩ := hs.four
  exact ⟨hs.small_aut ⟨w.toMonoidHom.comp p,w.injective.comp hp⟩,s,hl,hs'⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five :
    ∃ s : List PSL(2,ZMod 5), s.length = 4 ∧ Subgroup.closure {x | x ∈ s} = ⊤ := by
  have hs : Simple.ProjectiveSymplectic.{0,0} PSL(2,ZMod 5) :=
    ⟨0,ZMod 5,inferInstance,inferInstance,⟨(Symplectic.rankOneProjective _).symm⟩⟩
  let _ := ProjectiveSpecialLinearGroup.rank_two_simple
    (F := ZMod 5) (by rw [Nat.card_eq_fintype_card,ZMod.card]; decide)
  obtain ⟨s,hg,hl⟩ := hs.four
  exact ⟨s,hl,hg⟩

example : Symplectic.pair (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (1,0) (0,1) = 1 := by
  decide

example : Symplectic.pair (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) (1,0) (0,1) = 4 := by
  decide

end GI.Verification.SymplecticAudit

#print axioms GI.Verification.SymplecticAudit.action
#print axioms GI.Verification.SymplecticAudit.rank_one
#print axioms GI.Verification.SymplecticAudit.five
#print axioms GI.Simple.LargeSimpleAut.aut
