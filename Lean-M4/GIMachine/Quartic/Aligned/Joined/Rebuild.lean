import GIMachine.Quartic.Aligned.Joined.Header

/-!
# A single return program, including packet parsing

The meeting subroutine may return the saved input unchanged beside
its result. The decoder itself recovers the width, representative,
and compressed generators of the parent problem. Its uniform price
includes reading the complete saved word.
-/

namespace GI.RAM.QuarticJoined.Diagonal

open First GI.Faithful GI.Faithful.Linked

structure Rebuild where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k (a : Saved) s, high k s →
    RunsTo (code k) (s.set 0 a.wire) (s.set 0 a.result) (factor*(a.wire.length+1)^power)

theorem rebuild_exists : Nonempty Rebuild := by
  obtain ⟨p,A,b,h⟩ := Restrict.single_program
    (Saved.result_word id (Restrict.input Saved.wire))
  exact ⟨p,A,b,h⟩

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (root : Bits)
    (A B : x.Side) (u : Perm n) (l : A.Ready B u) (z : Answer l.packet.C.group)

def saved : Saved where
  width := s+n
  root := root
  original := l.packet.value.project (A.covers B).action
  left := l.first.project l.packet.C.host.action
  right := present l.packet.C.host l.second
  value := z.map (GeneratorCoset.project l.packet.C.host.action)

def joined := Driver.frame ((data root A B u).ready l) ++ reply l.packet.C.host z

theorem wire_eq : (saved root A B u l z).wire = joined root A B u l z := rfl

theorem result_eq : (saved root A B u l z).result =
    reply (A.covers B) (A.restorePair B l.packet.value u l.packet.inside z) :=
  restore_exact A B u l.packet z

theorem joined_bound (hz : Tables.Compact (s+n) z) :
    (joined root A B u l z).length + 1 ≤ 146*(root.length+s+n+2)^5 := by
  have hr := ((data_bound root A B u).2 l).trans (ready_bound _ _ _)
  have hw : (reply l.packet.C.host z).length ≤ cosetBound (s+n) + 1 := by
    cases z with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some z => exact Nat.succ_le_succ (present_bound _ _ (hz _ rfl))
  have h := (coset_bound (s+n)).trans
    (Nat.pow_le_pow_left (show s+n+2 ≤ root.length+s+n+2 by omega) 5)
  have hpos : 1 ≤ (root.length+s+n+2)^5 := Nat.one_le_pow _ _ (by omega)
  rw [joined,List.length_append,Driver.frame_length]
  omega

def rebuildCost (D : Rebuild) (s n : ℕ) :=
  D.factor * (146*(root.length+s+n+2)^5)^D.power

theorem Rebuild.realize (D : Rebuild) (K : ℕ) (hz : Tables.Compact (s+n) z)
    (v : State) (hv : high K v) :
    RunsTo (D.code K) (v.set 0 (joined root A B u l z))
      (v.set 0 (reply (A.covers B) (A.restorePair B l.packet.value u l.packet.inside z)))
      (rebuildCost root D s n) := by
  have h := D.run K (saved root A B u l z) v hv
  rw [wire_eq,result_eq] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (joined_bound root A B u l z hz) _))

end GI.RAM.QuarticJoined.Diagonal
