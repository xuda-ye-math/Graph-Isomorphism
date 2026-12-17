import Isomorphism.First.Quartic.Diagonal.Visible
import Isomorphism.First.Alternative.Short.Second.Visible

/-!
# Independent diagonal packet checks

Compile from one framed word for all degrees at once. Check the exact
payload and the complete return word, including a negative child reply.
No premise supplies either of the two intermediate cosets.
-/

namespace GI.Verification.QuarticDiagonalAudit

open GI.Faithful GI.RAM GI.RAM.ShortRead GI.RAM.First

abbrev Job := Σ d, Σ r : Short d, GeneratorCoset r.Top
abbrev Return := Σ x : Job, (x.2.1.diagonalInput x.2.1.computed x.2.2).Reply

def prepare (x : Job) := Second.keep x.2.1 x.2.2 []
def resume (y : Return) := Second.keep y.1.2.1 y.1.2.2
  ((y.1.2.1.diagonalInput y.1.2.1.computed y.1.2.2).encodeReply y.2)

example : ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (x : Job) (s : State), high k s →
    RunsTo (P k) (s.set 0 (prepare x))
      (s.set 0 (x.2.1.diagonalInput x.2.1.computed x.2.2).payload.encode)
      (A*((prepare x).length+1)^b) := by
  let r := fun x : Job => x.2.1
  let z := fun x : Job => x.2.2
  obtain ⟨hr,hz,_⟩ := Second.read_keep (r := r) (z := z) (w := fun _ => [])
    (Restrict.input prepare)
  exact Restrict.single_program (Diagonal.child (r := r) (z := z) hr hz)

example : ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (y : Return) (s : State), high k s →
    RunsTo (P k) (s.set 0 (resume y))
      (s.set 0 (y.1.2.1.wireReply (y.1.2.1.restore y.1.2.1.computed y.1.2.2 y.2)))
      (A*((resume y).length+1)^b) := by
  let r := fun y : Return => y.1.2.1
  let z := fun y : Return => y.1.2.2
  let wire := fun y : Return => ((r y).diagonalInput (r y).computed (z y)).encodeReply y.2
  obtain ⟨hr,hz,hv⟩ := Second.read_keep (r := r) (z := z) (w := wire)
    (Restrict.input resume)
  obtain ⟨t,l⟩ := parseShort (r := r) hr
  obtain ⟨hp,hq⟩ := Diagonal.paired (r := r) (z := z) hr hz
  exact Restrict.single_program
    (Pullback.restored (r := r) (z := z) (v := Sigma.snd) (shape (r := r) t l) hp hq hv)

example (d : ℕ) (r : Short d) (z : GeneratorCoset r.Top) :
    r.wireReply (r.restore r.computed z none) = [false] := rfl

#print axioms GI.RAM.ShortRead.Diagonal.synchronized
#print axioms GI.RAM.ShortRead.Diagonal.product
#print axioms GI.RAM.ShortRead.Diagonal.lift
#print axioms GI.RAM.ShortRead.Diagonal.combine
#print axioms GI.RAM.ShortRead.Diagonal.paired
#print axioms GI.RAM.ShortRead.Diagonal.local_list
#print axioms GI.RAM.ShortRead.Diagonal.local_diagonal
#print axioms GI.RAM.ShortRead.Diagonal.compact_raw
#print axioms GI.RAM.ShortRead.Diagonal.request
#print axioms GI.RAM.ShortRead.Diagonal.child
#print axioms GI.RAM.ShortRead.Diagonal.restored

end GI.Verification.QuarticDiagonalAudit
