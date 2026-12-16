import GIMachine.First.Affine.Refine.Cosets

/-!
# Direct register execution check for arbitrary normal intervals

Five input registers hold the degree and cap as unary strings followed by
the ambient, lower and upper generator lists. Register five receives
the exact transversal or an empty list in case of overflow.
-/

namespace GI.Verification.FirstCosets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables.Fixed

structure Job where
  d : ℕ
  k : ℕ
  x : ImageTask d k
  B : Node x
  U : Node x
  lt : B.group < U.group

def input (j : Job) : Fin 5 → Bits :=
  let code := (Codec.permutation j.x.b).list
  ![ones j.x.b,ones (SplitWork.threshold j.x),code.put (j.x.gens.map j.x.P.subtype),
    code.put (j.B.gens.map j.x.P.subtype),code.put (j.U.gens.map j.x.P.subtype)]

def output (j : Job) : Bits :=
  let rows := if j.B.width j.U ≤ SplitWork.threshold j.x then
      (j.B.enumerate j.U j.lt.le).reps else []
  (Codec.permutation j.x.b).list.put (rows.map j.x.P.subtype)

def context : Context Job := ⟨Fin 5,fun i j => input j i⟩

theorem formula : Word context output := by
  have h : Image.Data context Job.x :=
    ⟨Word.input context (0 : Fin 5),Word.input context (1 : Fin 5),Word.input context (2 : Fin 5)⟩
  have hb : Image.Given context Job.x Job.B := Word.input context (3 : Fin 5)
  have hu : Image.Given context Job.x Job.U := Word.input context (4 : Fin 5)
  apply Word.congr (Affine.Refine.Cosets.run h hb hu h.bound)
  intro j
  simp only [output,Affine.Refine.Cosets.round_eq j.B j.U j.lt.le]

theorem register_execution :
    ∃ p : Program, ∃ A k : ℕ, ∀ (s : State) (j : Job) (n : ℕ),
      (∀ i : Fin 5, s.reg i.val = input j i) → (∀ i, (input j i).length ≤ n) →
      (∀ i, 6 ≤ i → s.reg i = []) → ∃ cost,
        Executes p s (s.set 5 (output j ++ s.reg 5)) cost ∧ cost ≤ A*(n+1)^k :=
  formula.compile (fun i : Fin 5 => i.val) 5 6 (fun i => by omega) (by decide)
    (fun i => i.isLt.ne)

#print axioms formula
#print axioms register_execution
#print axioms GI.RAM.First.Affine.Refine.Cosets.prune_eq
#print axioms GI.RAM.First.Affine.Refine.Cosets.same_iff
#print axioms GI.RAM.First.Affine.Refine.Cosets.pruned
#print axioms GI.RAM.First.Affine.Refine.Cosets.round_succ
#print axioms GI.RAM.First.Affine.Refine.Cosets.round_eq
#print axioms GI.RAM.First.Affine.Refine.Cosets.bound
#print axioms GI.RAM.First.Affine.Refine.Cosets.run
#print axioms GI.RAM.First.Affine.Refine.small
#print axioms GI.RAM.First.Affine.Refine.enumeration

end GI.Verification.FirstCosets
