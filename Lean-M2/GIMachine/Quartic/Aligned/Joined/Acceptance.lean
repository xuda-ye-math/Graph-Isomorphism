import GIMachine.Quartic.Aligned.Joined.Keep
import GIMachine.Quartic.Aligned.Common.Decode
import GIMachine.Quartic.Aligned.Common.Compile

/-!
# The return wire of a common comparison

Read the width and translation word from the first saved coset.
The common decoder applies the first projection, exact translation
and ordered compression. The result contains a ready packet only
when a further ordinary call remains.
-/

namespace GI.RAM.QuarticJoined

open Formula First GI.Faithful
open GI.RAM.Quartic.Aligned.Common

structure Comparison where
  op : Decoder
  packet : Bits
  generators : List (Perm op.width)
  right : Bits
  value : Tables.Answer op.K

namespace Comparison

variable (q : Comparison)

def left : GeneratorCoset (Perm q.op.width) := ⟨q.generators,q.op.rep⟩

def ready := Driver.frame q.packet ++
  (Driver.frame ((Payload.cosetCodec q.op.width).put q.left) ++ q.right)

def wire := Driver.frame q.ready ++ response q.op.cover q.value

def result := retained q.op.host q.ready (q.op.decode q.value)

variable {α : Type} {Γ : Context α} (a : α → Comparison)

theorem result_word (h : Word Γ (fun i => (a i).wire)) :
    Word Γ (fun i => (a i).result) := by
  obtain ⟨hr,hv⟩ := Fields.split (w := fun i => (a i).ready)
    (tail := fun i => response (a i).op.cover (a i).value) h
  obtain ⟨_,hs⟩ := Fields.split (w := fun i => (a i).packet)
    (tail := fun i => Driver.frame ((Payload.cosetCodec (a i).op.width).put (a i).left) ++
      (a i).right) hr
  obtain ⟨hl,_⟩ := Fields.split (w := fun i => (Payload.cosetCodec (a i).op.width).put (a i).left)
    (tail := fun i => (a i).right) hs
  have hn := (hl.field (Num.const _ 1)).congr (fun i => Diagonal.dimension (a i).left)
  obtain ⟨_,hb⟩ := split_list (fun i => (a i).generators)
    (fun i => (Codec.permutation (a i).op.width).put (a i).op.rep) hn hl
  have hy := decode_word (fun i => (a i).op) (fun i => (a i).value)
    ((Fields.frame_word hn.put).append ((Fields.frame_word hb).append hv))
  exact (insert_word hr hy).congr (fun i => insert_eq (a i).op.host _ _)

end Comparison

structure Acceptance where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k (q : Comparison) s, high k s →
    RunsTo (code k) (s.set 0 q.wire) (s.set 0 q.result) (factor*(q.wire.length+1)^power)

theorem acceptance_exists : Nonempty Acceptance := by
  obtain ⟨p,A,b,h⟩ := compile_family Comparison.wire Comparison.result Comparison.result_word
  exact ⟨p,A,b,h⟩

end GI.RAM.QuarticJoined
