import Isomorphism.First.Driver.Program
import GIMachine.Driver.Raw

/-!
# Reducing intersection stack proofs to unframed register operations

The local code needs only a plain saved-word register. The compiler
handles every frame on the stack in time linear in its length.
-/

namespace GI.Graph.FirstPlans

open GI.RAM

def Stack.ofRaw {inner : Interface} {D : Drivers} {R : RAM.Driver.Registers}
    (slot : R.slot = inner.slot) (mode : ∀ d s, inner.prepared d s → s.reg R.mode = [])
    (P : RAM.Driver.Buffer R) (clean : ∀ d s, inner.prepared d s → P.clean s)
    (B : RAM.Driver.Code) (A k : ℕ)
    (raw : ∀ d (hd : 5 ≤ d), RAM.Driver.RawLocal P B (inner.prepared d) (wire d)
      (fun x => x.Good) (D d hd) A k) :
    Stack inner D where
  registers := R
  slot := slot
  mode := mode
  body := P.compile B
  A := (33*A+20)*A
  k := k+k
  intervals d hd := (raw d hd).compile (clean d)

end GI.Graph.FirstPlans
