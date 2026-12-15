import GIMachine.Quartic.Aligned.Joined.Decoder

/-!
# Recovering the decoder arguments from the saved packet

The first permutation on the common side is present even if its
generator list is empty. Reading the dimension from that field avoids
a separate width register. The original paired representative is the
last field of the saved packet.
-/

namespace GI.RAM.QuarticJoined.Diagonal

open Formula First GI.Faithful GI.Faithful.Linked
open GI.RAM.Quartic.Aligned.Common

variable {t : ℕ}

theorem dimension (z : GeneratorCoset (Perm t)) :
    field ((Payload.cosetCodec t).put z) 1 = t := by
  change field ((Codec.nat.put z.generators.length ++
    z.generators.flatMap (Codec.permutation t).put) ++
    (Codec.permutation t).put z.rep) (0+1) = t
  rw [List.append_assoc, field_succ]
  cases z.generators with
  | nil => rw [List.flatMap_nil,List.nil_append,permutation_fields,tableValues,fields_cons,field_zero]
  | cons a l =>
    rw [List.flatMap_cons,permutation_fields a,tableValues,fields_cons,
      List.append_assoc,List.append_assoc,field_zero]

structure Saved where
  width : ℕ
  root : Bits
  original : GeneratorCoset (Perm (width+width))
  left : GeneratorCoset (Perm width)
  right : Bits
  value : Answer (Perm width)

namespace Saved

variable (z : Saved)

def packet := Driver.frame z.root ++ (Payload.cosetCodec (z.width+z.width)).put z.original

def ready := Driver.frame z.packet ++
  (Driver.frame ((Payload.cosetCodec z.width).put z.left) ++ z.right)

def wire := Driver.frame z.ready ++ encode z.value

noncomputable def result := encode (transform z.original.rep z.value)

variable {α : Type} {Γ : Context α} (a : α → Saved)

theorem arguments (h : Word Γ (fun i => (a i).wire)) :
    Word Γ (fun i => input (a i).original.rep (a i).value) := by
  obtain ⟨hr,hv⟩ := Fields.split (w := fun i => (a i).ready)
    (tail := fun i => encode (a i).value) h
  obtain ⟨hp,hs⟩ := Fields.split (w := fun i => (a i).packet)
    (tail := fun i => Driver.frame ((Payload.cosetCodec (a i).width).put (a i).left) ++
      (a i).right) hr
  obtain ⟨hl,_⟩ := Fields.split (w := fun i => (Payload.cosetCodec (a i).width).put (a i).left)
    (tail := fun i => (a i).right) hs
  have hn := (hl.field (Num.const _ 1)).congr (fun i => dimension (a i).left)
  obtain ⟨_,hc⟩ := Fields.split (w := fun i => (a i).root)
    (tail := fun i => (Payload.cosetCodec ((a i).width+(a i).width)).put (a i).original) hp
  obtain ⟨_,hb⟩ := split_list (fun i => (a i).original.generators)
    (fun i => (Codec.permutation ((a i).width+(a i).width)).put (a i).original.rep)
    (hn.add hn) hc
  exact (Fields.frame_word hn.put).append ((Fields.frame_word hb).append hv)

theorem result_word (h : Word Γ (fun i => (a i).wire)) :
    Word Γ (fun i => (a i).result) :=
  transform_word (fun i => (a i).value) (b := fun i => (a i).original.rep) (arguments a h)

end Saved
end GI.RAM.QuarticJoined.Diagonal
