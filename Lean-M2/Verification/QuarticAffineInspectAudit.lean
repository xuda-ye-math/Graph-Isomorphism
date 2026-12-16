import GIMachine.Quartic.Affine.Inspect.Result
import GIMachine.First.Labels.Transform

/-!
# Audit of principal layer inspection

Only a frame packet and the list of subgroup generators are present on
the input wire. The program must return the branch tag and, when the
restriction is strict, the full child record. Its exponent is uniform
over all numbered frames and normal subgroups.
-/

noncomputable section

namespace GI.Verify.QuarticAffineInspect

open GI.RAM GI.RAM.First GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Inspect

def input (z : Layer) : Bits :=
  Labels.pair (packet z.u z.x) ((Codec.permutation z.m).list.put (z.l.map z.u))

theorem transforms : Labels.Transform input Layer.result := by
  intro α Γ z h
  obtain ⟨hw,hl⟩ := Labels.readPair h
  exact inspectLayer (Data.read (M := fun a => (z a).M) hw)
    (fun a => (z a).view) (fun a => (z a).l) hl (fun a => (z a).hs) (fun a => (z a).hn)

theorem uniform : ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (z : Layer) (s : State),
    high k s → RunsTo (P k) (s.set 0 (input z))
      (s.set 0 (Principal.inspectCode z.u (z.M.inspectLayer z.l z.hs z.hn)))
      (A * ((input z).length + 1)^b) :=
  transforms.program

#print axioms Data.endAdjoin
#print axioms Data.endCentral
#print axioms Data.centerVisible
#print axioms Ready.central
#print axioms Ready.first
#print axioms Ready.field
#print axioms Ready.split
#print axioms inspectLayer
#print axioms uniform

end GI.Verify.QuarticAffineInspect
