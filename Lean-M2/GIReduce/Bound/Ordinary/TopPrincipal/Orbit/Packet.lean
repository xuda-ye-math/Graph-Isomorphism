import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Slots
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Select

/-!
# Direct ordinary transport on short retained packets

The concrete test uses only a subgroup index and the number of
retained letters. Each successful call pays for the executed ordinary
requests, the cosets and the single affine correction. No auxiliary
span service or further geometric data is needed in this branch.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

variable [DecidableEq P] (L : N.LetterCover) (hs : N.action.Simple)
    (hn : 0 < N.dimension) (cap k : ℕ)

def Ready : Prop := L.index ≤ cap ∧ L.count ≤ 8*k*d

instance readyTest : Decidable (Ready L cap k) := by
  unfold Ready
  infer_instance

def slotFee (N : Frame.{0,0} p P d) :=
  cap * (LetterCover.cap (8*k*d)+1) + (N.dimension+1)^30 + 1

def slotCell (h : Ready L cap k) (x : N.VectorPair) (i j : Fin (singleton N hn).count) :
    Cell N ((singleton N hn).entries x i j) (slotFee cap k N) := by
  let z := L.vector x.source x.target hs x.left
  refine ⟨compress N z.answer,?_,z.charge,?_⟩
  · rw [singleton_eq,compress_exact]
    exact z.exact
  refine (L.vector_bound _ _ hs x.left).trans (le_trans ?_ (Nat.le_add_right _ 1))
  rw [← L.index_eq]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul h.1 (Nat.succ_le_succ (LetterCover.cap_mono h.2))) _

def direct (h : Ready L cap k) : Engine N (slotFee cap k N) where
  chart := singleton N hn
  setup := 1
  limit := Nat.le_add_left _ _
  solve := slotCell L hs hn cap k h

def viaPacket {b : ℕ} (fallback : ¬ Ready L cap k → Engine N b) :
    Engine N (slotFee cap k N + b) :=
  if h : Ready L cap k then
    extend (direct L hs hn cap k h) 0 ((zero_add _).le.trans (Nat.le_add_right _ _))
  else extend (fallback h) 1 (Nat.add_le_add_right (Nat.le_add_left _ _) _)

end GI.Vector.Affine.Frame.Projected
