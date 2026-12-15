import GIMachine.Perm.InverseSearch

/-!
# A fixed bit program for inversion

The same program accepts all orders, including the empty permutation.
Preimage search costs at most a cubic number of bit operations per point.
-/

namespace GI.RAM

namespace Inverse

def init : Program :=
  .seq (copy 0 3 4) (.seq (readUnary 3 7) (.seq (clear 3) (copy 7 2 4)))

variable {n : Nat} (σ : Equiv.Perm (Fin n))

def initialized : State :=
  ((State.initial ((Codec.permutation n).put σ)).set 7 (ones n)).set 2 (ones n)

theorem init_exec :
    RunsTo init (State.initial ((Codec.permutation n).put σ))
      (initialized σ) (15 * (n+1)^2 + 17*n + 13) := by
  let s := State.initial ((Codec.permutation n).put σ)
  have cp := copy_exec s (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide) rfl
  rw [show s.reg 3 = [] from rfl, List.append_nil,
    show s.reg 0 = (Codec.permutation n).put σ from rfl] at cp
  have h := readUnary_exec (s.set 3 ((Codec.permutation n).put σ))
    (show 3 ≠ 7 by decide) n (entries σ) (by simp [permutation_put])
  simp only [show (s.set 3 ((Codec.permutation n).put σ)).reg 7 = [] from rfl,
    List.append_nil, State.set_set] at h
  have c := copy_exec (s.set 7 (ones n)) (i := 7) (j := 2) (k := 4)
    (by decide) (by decide) (by decide) rfl
  rw [State.set_here, show (s.set 7 (ones n)).reg 2 = [] from rfl,
    List.append_nil, ones_length] at c
  have e' := (clear_exec ((s.set 3 (entries σ)).set 7 (ones n)) 3 (entries σ) (by simp)).seq
    (show Executes (copy 7 2 4) (((s.set 3 (entries σ)).set 7 (ones n)).set 3 [])
      (initialized σ) (13*n+3) from by
        rw [State.swap_set _ (show 7 ≠ 3 by decide), State.set_set,
          s.set_eq (show s.reg 3 = [] from rfl)]
        exact c)
  exact (cp.seq (h.seq e')).within.mono (by
    have := permutation_size σ
    have := entries_size σ
    omega)

end Inverse

def inverse : Program := .seq Inverse.init
  (.seq (writeEntries Inverse.point) (prependUnary 7 1))

theorem inverse_run {n : Nat} (σ : Equiv.Perm (Fin n)) :
    RunsIn inverse ((Codec.permutation n).put σ)
      ((Codec.permutation n).put σ.symm) (128 * (n+2)^4) := by
  let s := Inverse.initialized σ
  have spec := Inverse.point_spec (s := s) (σ := σ) rfl rfl (by
    intro i hi hne
    simp [s, Inverse.initialized, State.initial, hne, show i ≠ 0 by omega, show i ≠ 2 by omega])
  obtain ⟨u, h, b⟩ := writeEntries_exec spec _ (.refl _) n le_rfl rfl rfl rfl
  rw [firstEntries_self] at h
  have e := (Inverse.init_exec σ).seq (h.within.seq
    (prependUnary_exec _ (show 7 ≠ 1 by decide) n (by simp [s, Inverse.initialized])).within)
  refine e.application ?_ ?_
  · simp [s, Inverse.initialized, State.initial, permutation_put]
  · have hout := permutation_size σ.symm
    have hin := permutation_size σ
    unfold Inverse.pointCost Inverse.stepCost accessCost at b
    ring_nf at b hout hin ⊢
    omega

end GI.RAM
