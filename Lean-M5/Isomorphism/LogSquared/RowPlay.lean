import Isomorphism.LogSquared.TablePacket
import Isomorphism.LogSquared.RowVisible
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Linear
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative

/-!
# Playing the refined table in the full permutation cover

Only the linear image has a composition bound. Its kernel is computed
on the original cover before any short calls are made. The charge
records the entry ledger and the table dialogue. The kernel computation
and final correction still require their own bit implementations.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.LogSquared.Models

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Matching
namespace Native
variable [Nontrivial N.V] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (hd : 5 ≤ d) (x : N.VectorPair) {b : ℕ} (L : MatchTable.Local (joined C c main) b)

def linearHint (N : Frame.{0,0} p P d) :
    Hint d (Relative.presentation N) N.action.left.rangeRestrict :=
  Matching.base d _ _ N.action.left.rangeRestrict_surjective N.bounded
    (Radical.Linear.kernel N) ((Radical.Linear.exact_kernel N).trans
      N.action.left.ker_rangeRestrict.symm)

def rowSize (N : Frame.{0,0} p P d) :=
  16 + Fintype.card P + N.gens.length + N.action.weight

theorem row_packet :
    (MatchTable.input (joined C c main) x L).measure (Relative.presentation N) ≤
      (rowSize N+2)^packetPower (132+widthPower) := by
  apply Matching.packet
  · unfold rowSize; omega
  · unfold rowSize; omega
  · change N.gens.length ≤ rowSize N
    unfold rowSize; omega
  · exact (bounds C c main).1.trans (Nat.pow_le_pow_left (by unfold rowSize; omega) _)
  · intro i j z h
    have hs := MatchTable.short _ x L i j z h
    rw [Nat.card_eq_fintype_card,← sq] at hs
    exact hs.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

def matchRows : Script d (Tables.Answer N.G) :=
  Matching.solve (linearHint N) main hd (Nat.le_add_right _ _)
    (table_visible C c main x L)

def runRows : Script d N.Raw :=
  .charge (MatchTable.entryWork (joined C c main) x L)
    ((matchRows C c main hd x L).bind fun z => .done (Frame.Coordinate.finish C.simple x z))

variable (f : Matching.Replies d)

theorem row_requests :
    (runRows C c main hd x L).requests f = (matchRows C c main hd x L).requests f := by
  simp only [runRows,Query.requests,Query.requests_bind,List.append_nil]

theorem row_correct
    (hf : ∀ j ∈ (runRows C c main hd x L).requests f, j.Good (f j)) :
    x.Good ((runRows C c main hd x L).run f) := by
  rw [row_requests] at hf
  simp only [runRows,Query.run,Query.run_bind]
  apply MatchTable.correct _ _ L C.simple
  exact Matching.solve_correct (linearHint N) main hd (Nat.le_add_right _ _)
    (table_visible C c main x L) f hf

theorem row_shape (j : Faithful.Internal d)
    (hj : j ∈ (runRows C c main hd x L).requests f) :
    Matching.Reached d (Fintype.card P) j := by
  rw [row_requests] at hj
  exact Matching.solve_shape (linearHint N) main hd (Nat.le_add_right _ _)
    (table_visible C c main x L) f j hj

end Native
end GI.LogSquared.Coordinates
end
