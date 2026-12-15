import Isomorphism.First.Alternative.Short.Compress.Price
import Isomorphism.First.Alternative.Short.Compress.Reply

/-!
# Independent checks for four-list short compression

The two record words below share all fields except the four counted
generator lists. The same polynomial applies for every scratch offset.
-/

namespace GI.Verification.ShortCompressionAudit

open GI.Faithful GI.RAM GI.RAM.First

variable {d : ℕ}

def record (r : Short d) (f : List (Perm r.sourceDegree) → List (Perm r.sourceDegree)) :
    Bits :=
  let c := Codec.permutation r.sourceDegree
  Codec.nat.put r.sourceDegree ++
    (c.list.put (f (r.numbered.gens.map r.onSource)) ++
    (c.list.put (f (r.relations.map r.onSource)) ++
    ((c.list.put (f (r.left.generators.map r.onSource)) ++ c.put (r.onSource r.left.rep)) ++
     (c.list.put (f (r.right.generators.map r.onSource)) ++ c.put (r.onSource r.right.rep)))))

theorem exact_input (r : Short d) :
    r.raw.encode = record r id ∧ (record r id).length+1 ≤ (16+r.encode.length)^16 :=
  ⟨rfl,r.raw_length⟩

theorem exact_output (r : Short d) :
    r.internal.payload.encode = record r compressGenerators := by
  rw [← r.raw_compressed]
  rfl

theorem expanded :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k d (r : Short d) (s : State),
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo (P k) (s.set 0 (record r id)) (s.set 0 (record r compressGenerators))
        (A*(16+r.encode.length)^b) := by
  obtain ⟨P,A,b,h⟩ := Short.compress_measure
  refine ⟨P,A,b,?_⟩
  intro k d r s hh
  rw [← exact_output]
  exact h k d r s hh

theorem reply (r : Short d) (z : r.internal.Reply) :
    (Payload.cosetCodec r.sourceDegree).option.put
      ((r.extract z).map (GeneratorCoset.project r.onSource)) =
    (Payload.cosetCodec r.internal.degree).option.put
      (z.map (GeneratorCoset.project r.internal.cover.group.subtype)) :=
  r.extract_wire z

#print axioms FourLists.compress
#print axioms FourLists.pack
#print axioms FourLists.internal
#print axioms Short.raw_compressed
#print axioms FourLists.split_list
#print axioms FourLists.split_coset
#print axioms FourLists.fields
#print axioms FourLists.program
#print axioms Short.compress_uniform
#print axioms Short.compress_program
#print axioms FourLists.bound
#print axioms Short.raw_units
#print axioms Short.raw_length
#print axioms Short.compress_measure
#print axioms Numbered.recover_numbered
#print axioms Short.extract_wire
#print axioms exact_input
#print axioms exact_output
#print axioms expanded
#print axioms reply

end GI.Verification.ShortCompressionAudit
