import Isomorphism.Quartic.Graph.Lower.Execution
import Isomorphism.First.Quartic.Impose.Result

/-!
# A degree-independent lower stage

The first segment performs the entire sweep. The continuation is
invoked on the table of merged answers with the same multiplier as
for the child jobs. The positive setup charge pays for all local work
without increasing this multiplier across the recursive calls.
-/

noncomputable section

namespace GI.Quartic.Table.Lower

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Listed GI.Tables

namespace Round

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)
    (a : Round r) {C : Control.Code} {F : ℕ}

theorem full_price (cost : price H I a.j.M ≤ F) :
    price H I a.j.M + F * a.sweep.localCost a.j.g +
      F * (a.last.localCost a.j.g + 1) ≤ F * (a.full.localCost a.j.g + 1) := by
  have h := cost.trans (Nat.le_mul_of_pos_right F a.setup_pos)
  rw [full_cost, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

theorem run (h₀ : C.low = low H deg) (h₁ : C.next = next H I)
    (cost : price H I a.j.M ≤ F)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D)
    (s : State) (hs : a.j.Ready deg s) :
    Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (Control.back (a.j.answer (a.full.run a.j.g))))
      (a.full.requests a.j.g) (F * (a.full.localCost a.j.g + 1)) := by
  have rest : Control.Moves deg C (a.j.port k) (s.set 0 (a.continueAt H))
      (s.set 0 (Control.back (a.j.answer (a.last.run a.j.g))))
      (a.last.requests a.j.g) (F * (a.last.localCost a.j.g + 1)) :=
    fun cont => tail a.z.p.action a.z.p.kernel a.parents (a.z.p.count_pos a.pos)
      (a.z.p.count_le.trans a.rows) a.parent_small s hs cont
  rw [full_run, full_requests]
  intro _ _ _ cont
  exact Segment.mono (Segment.append (a.scheduled H I hs h₀ h₁ tail) rest)
    (a.full_price H I cost) cont

end Round

namespace Stage

variable {r : Rates} {deg k : ℕ}

theorem construct (H : Header r) (I : ImposeBlock deg k r) :
    ∃ P : Stage deg k H, P.low = Round.low H deg ∧ P.next = Round.next H I := by
  obtain ⟨A,b,bound⟩ := Round.price_bound H I
  refine ⟨⟨Round.low H deg, Round.next H I, A, b, ?_⟩, rfl, rfl⟩
  intro C h₀ h₁ j B U chief solvable small xs D F cost fits short tail
    n ρ ker c pos rows compact s hs _ _ _ cont
  let a : Round r :=
    ⟨j, B, U, chief, solvable, small, xs, fits, n, ρ, ker, c, pos, rows, compact, D, short⟩
  exact a.run H I h₀ h₁ ((bound _ j.M_pos).trans cost) tail s hs cont

def build (deg k : ℕ) (H : Header r) (hk : deg + 25 ≤ k) : Stage deg k H :=
  (construct H (ImposeBlock.build deg k r hk)).choose

theorem build_code (H : Header r) (hk : deg + 25 ≤ k) :
    (build deg k H hk).low = Round.low H deg ∧
    (build deg k H hk).next = Round.next H (ImposeBlock.build deg k r hk) :=
  (construct H (ImposeBlock.build deg k r hk)).choose_spec

end Stage

end GI.Quartic.Table.Lower
