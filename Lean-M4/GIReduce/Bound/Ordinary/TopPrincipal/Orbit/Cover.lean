import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Rounds
import GIReduce.Position.Batches.Transversal

/-!
# One scalar-quotient traversal for all vectors

Run the bounded search on right cosets of the commutant scalars.
A successful list also covers the orbit of every projective vector.
No test of the numerical index is part of the construction.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

open GI.Position.Batches

def scalar (N : Frame.{0,0} p P d) (g : N.G) :=
  N.adjointFrame.linearTest [g]

theorem scalar_iff (N : Frame.{0,0} p P d) (g : N.G) :
    scalar N g = true ↔ g ∈ N.Scalars := by
  apply (N.scalar_test [g]).trans
  exact ⟨fun h => h (Subgroup.subset_closure (List.mem_singleton_self _)),
    fun h => (Subgroup.closure_le _).mpr fun x hx => (List.mem_singleton.mp hx).symm ▸ h⟩

def list (N : Frame.{0,0} p P d) (cap : ℕ) : Option (List N.G) :=
  let := cosetEq N.Scalars (scalar N) (scalar_iff N)
  Bounded.representatives (cosets N.Scalars) (QuotientGroup.mk 1) N.gens cap

variable {cap : ℕ} {L : List N.G}

theorem excess (h : list N cap = none) : cap < N.Scalars.index := by
  let := cosetEq N.Scalars (scalar N) (scalar_iff N)
  by_contra! hs
  have ht : Small (cosets N.Scalars) cap (listGroup N.gens) (QuotientGroup.mk 1) := by
    intro s _
    let := Fintype.ofFinite (N.G ⧸ N.Scalars)
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hs
    exact s.card_le_univ.trans hs
  obtain ⟨R,hr⟩ := ht.representatives
  rw [list,hr] at h
  contradiction

theorem cover (h : list N cap = some L) (v : N.V) :
    L.length ≤ cap ∧ Bounded.Transversal (action N) (point N v) N.gens L := by
  let := cosetEq N.Scalars (scalar N) (scalar_iff N)
  obtain ⟨hl,ht⟩ := Bounded.representatives_valid h
  refine ⟨hl,ht.one,ht.inside,?_⟩
  intro g hg
  obtain ⟨r,hr,he⟩ := ht.complete g hg
  have hm := (cosets_iff N.Scalars r g).mp he
  have hx := scalar_fixes (r*g⁻¹) hm v
  rw [RightAction.act_mul,← RightAction.act_eq_iff] at hx
  exact ⟨r,hr,hx.symm⟩

end GI.Vector.Affine.Frame.Projected
