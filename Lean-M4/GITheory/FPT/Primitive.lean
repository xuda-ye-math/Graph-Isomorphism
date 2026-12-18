import GITheory.FPT.Height
import GITheory.Group.Height.Primitive.Strict
import GITheory.Group.Height.Nonalternating

/-!
# Primitive and proper subgroup margins under classification

Both margins use the same outer estimates obtained from the classified families.
-/

namespace GI.CFSG

open GI.Simple GI.Height Equiv

theorem Factors.primitive_alt {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (main : CFSG.Factors) (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (RightAction.ofPerm D.subtype).Primitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t) :
    height D + 3 ≤ Alternating.price t :=
  Height.primitive_alt_of_estimates main main.outer_estimates ht h D hp hn hs

theorem Factors.proper_nonalt {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : CFSG.Factors) (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T)
    (H : Subgroup (MulAut T)) (hm : ¬ inner T ≤ H) :
    height H < price T :=
  Height.proper_nonalt_of_estimates main main.outer_estimates ho ht H hm

theorem primitive_alt {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (main : CFSG) (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (RightAction.ofPerm D.subtype).Primitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t) :
    height D + 3 ≤ Alternating.price t :=
  main.factors.primitive_alt ht h D hp hn hs

theorem proper_nonalt {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : CFSG) (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T)
    (H : Subgroup (MulAut T)) (hm : ¬ inner T ≤ H) :
    height H < price T :=
  main.factors.proper_nonalt ho ht H hm

end GI.CFSG
