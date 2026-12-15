import GITheory.FPT.Primitive

/-!
# Checking the two strict height bounds with a single classification premise
-/

namespace GI.Verification.Catalog

open GI.Simple GI.Height Equiv

#check CFSG.primitive_alt
#check CFSG.proper_nonalt

example {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (main : CFSG) (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (RightAction.ofPerm D.subtype).Primitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t) :
    height D + 3 ≤ Alternating.price t :=
  CFSG.primitive_alt main ht h D hp hn hs

example {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : CFSG) (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T)
    (H : Subgroup (MulAut T)) (hm : ¬ inner T ≤ H) :
    height H < price T :=
  CFSG.proper_nonalt main ho ht H hm

#print axioms CFSG.primitive_alt
#print axioms CFSG.proper_nonalt

end GI.Verification.Catalog
