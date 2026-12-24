import GITheory.Group.Height.Outer.Local
import CFSG.Blueprint.Catalog

/-!
# Using the catalogue Schreier theorem

The two definitions of the outer group quotient `MulAut T` by the range
of the same conjugation map. Thus the solvability conclusion can be
passed directly to the local height estimate. Perfectness supplies the
noncommuting pair required by the catalogue theorem.
-/

namespace GI.Simple.ExceptionalBridge

open _root_.CFSG.Blueprint _root_.CFSG.Open
open GI.Height.OuterBudget

/-- The catalogue formulation of Schreier's theorem. Here `inner X` is
the range of the homomorphism sending an element to conjugation by it. -/
def CatalogSchreier : Prop :=
  ∀ (X : Type) [Group X] [Finite X] [IsSimpleGroup X],
    (∃ a b : X, a * b ≠ b * a) → Catalog X →
      Group.IsSolvable (MulAut X ⧸ inner X)

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
  {t : StatedLieTag} {p f : ℕ}

theorem solvable_of_catalog (hs : CatalogSchreier) (h : Catalog T) :
    Group.IsSolvable (Outer T) := by
  have hn : ∃ a b : T, a * b ≠ b * a := by
    by_contra! hc
    exact Group.IsPerfect.not_isMulCommutative T (isMulCommutative_iff.mpr hc)
  exact hs T hn h

theorem low_of_catalog (hs : CatalogSchreier) (h : Catalog T) : Low T :=
  .of_solvable (solvable_of_catalog hs h)

theorem low_of_exceptionalRep (hs : CatalogSchreier) (h : ExceptionalRep T) : Low T :=
  low_of_catalog hs (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem low_of_reeTits (hs : CatalogSchreier) (ht : t ∈ reeTitsTags)
    (h : ReeTitsModel T t p f) : Low T :=
  low_of_exceptionalRep hs (Or.inr (Or.inl ⟨t,p,f,ht,h⟩))

theorem low_of_chevalley (hs : CatalogSchreier) (ht : t ∈ chevalleyExceptionalTags)
    (h : ChevalleyExceptionalModel T t p f) : Low T :=
  low_of_exceptionalRep hs (Or.inl ⟨t,p,f,ht,h⟩)

end GI.Simple.ExceptionalBridge
