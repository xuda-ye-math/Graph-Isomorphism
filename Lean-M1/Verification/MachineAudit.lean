import GIMachine.Perm.Inverse
import GIMachine.Graph.WitnessProgram
import GIMachine.Graph.Degree
import GIMachine.Graph.Edgeless
import GIMachine.Execution

/-!
# Bit-program audit

The statements use explicit words and final registers. The executable
examples below are regression checks in addition to the proofs.
-/

namespace GI.Verification

open RAM

private def images {n : Nat} (f : Fin n → Fin n) : List Bool :=
  Codec.unary n ++ ((List.finRange n).flatMap fun x => Codec.unary ((f x).val + 1))

private theorem images_eq {n : Nat} (f : Fin n → Fin n) :
    images f = Witness.candidate f := by
  unfold images Witness.candidate
  change _ = Codec.nat.put (List.ofFn f).length ++ (List.ofFn f).flatMap (Codec.label n).put
  rw [List.length_ofFn, List.ofFn_eq_map, List.flatMap_map]
  rfl

private theorem perm_eq {n : Nat} (σ : Equiv.Perm (Fin n)) :
    images σ = (Codec.permutation n).put σ := images_eq _

def produced (p : Program) (input : Bits) (fuel : Nat) : Option Bits :=
  (RAM.run fuel ⟨[p], State.initial input⟩).map fun r => r.2.reg 1

theorem produced_of_runs {p : Program} {input output : Bits} {bound : Nat}
    (h : RunsIn p input output bound) : produced p input bound = some output := by
  obtain ⟨c, s, h, he, hc⟩ := h
  simp [produced, h.run_eq bound (by omega), he]

example {n : Nat} (σ τ : Equiv.Perm (Fin n)) :
    produced compose (images σ ++ images τ) (128 * (n+2)^3) =
      some (images fun i => τ (σ i)) := by
  rw [perm_eq, perm_eq]
  have h := produced_of_runs (compose_run σ τ)
  rw [← perm_eq] at h
  exact h

example {n : Nat} (σ : Equiv.Perm (Fin n)) :
    produced inverse (images σ) (128 * (n+2)^4) = some (images σ.symm) := by
  rw [perm_eq, perm_eq]
  exact produced_of_runs (inverse_run σ)

example {n : Nat} (r t : Rows n) (G H : SimpleGraph (Fin n))
    (hr : Presents r G) (ht : Presents t H) (f : Fin n → Fin n) :
    produced Witness.program (encodeInput r t ++ images f) (2048 * (n+2)^6) = some [true] ↔
      Function.Bijective f ∧ ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j) := by
  rw [images_eq]
  change produced Witness.program (Witness.wire r t f) _ = _ ↔ _
  rw [produced_of_runs (Witness.check_bound r t f hr ht)]
  simp only [Option.some.injEq, List.cons.injEq, and_true, checkTable_iff hr ht]
  constructor
  · rintro ⟨σ, rfl, ok⟩
    exact ⟨σ.bijective, ok⟩
  · rintro ⟨h, ok⟩
    exact ⟨Equiv.ofBijective f h, rfl, ok⟩

private def path : Rows 3 :=
  fun i => if i.val = 0 then [1] else if i.val = 1 then [2,0] else [1]

private def triangle : Rows 3 :=
  fun i => if i.val = 0 then [1,2] else if i.val = 1 then [2,0] else [0,1]

private def cycle3 (i : Fin 3) := i + 1
private def flip (i : Fin 3) := 2 - i

#guard produced compose (images cycle3 ++ images flip) 10000 == some (images (flip ∘ cycle3))
#guard produced compose (images cycle3 ++ images flip) 10000 != some (images (cycle3 ∘ flip))
#guard produced inverse (images cycle3) 20000 == some (images (fun i : Fin 3 => i+2))
#guard produced inverse [false] 100 == some [false]
#guard produced (Degree.program 0) (encodeInput path triangle) 10000 == some [true,true,false]
#guard produced (Degree.program 5) (encodeInput path triangle) 10000 == some (Codec.unary 5)
#guard produced Witness.program (Witness.wire path path flip) 100000 == some [true]
#guard produced Witness.program (Witness.wire path triangle id) 100000 == some [false]
#guard produced Witness.program (Witness.wire path path (fun _ => 0)) 100000 == some [false]
#guard produced Witness.program (Witness.wire (fun i : Fin 0 => i.elim0)
  (fun i => i.elim0) id) 1000 == some [true]

#print axioms GI.RAM.compose_right_run
#print axioms GI.RAM.inverse_run
#print axioms GI.RAM.Degree.internal_run
#print axioms GI.RAM.Witness.accepts_iff
#print axioms GI.RAM.Witness.rejects_iff

end GI.Verification
