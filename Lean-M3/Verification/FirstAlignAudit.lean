import Isomorphism.First.Caller.Align.Program

/-!
# Independent checks of the aligned packet

A three-cycle distinguishes forward generator images from inverse
transporter lookups. A second check expands the exact optional
wire and price with no structural hypothesis on the grid.
-/

namespace GI.Verification.FirstAlignAudit

open GI.RAM GI.Tables GI.RAM.First.Align GI.Graph.FirstPlans.Frame.Layers

def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

set_option maxRecDepth 4096 in
theorem directions :
    let xs := [2,0,1]
    let w := coset [cycle,cycle] cycle
    countAt w = 2 ∧ childImage 3 xs w 0 1 = 2 ∧ childImage 3 xs w 1 1 = 2 ∧
      targetIndex 3 xs w 1 = 2 ∧ targetIndex 3 xs w 0 = 1 ∧ atShift 3 w 0 = 1 := by
  decide

theorem concrete {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Faithful.Numbered d s G) (p : Layer ρ σ) (i j : Fin m) (c : Cells G n)
    (k : ℕ) (u : State) (lo : First.low u) (hi : First.high k u) :
    let input := Codec.nat.put i.val ++ (Codec.nat.put j.val ++ context R p c)
    let output := match transporter R σ i j with
      | none => [false]
      | some z => true :: (First.Blocks.raw R p i c z.rep).encode
    RunsTo (align.program k) (u.set 0 input) (u.set 0 output)
      (align.A k * (input.length+2)^align.b) ∧
    output.length ≤ (align.A 0+1)*(input.length+2)^(align.b+1) :=
  ⟨align.run k R p i j c u lo hi,align.output_length R p i j c⟩

#print axioms directions
#print axioms transport_word
#print axioms projected
#print axioms projected_some
#print axioms stabilizers_eq
#print axioms grid_eq
#print axioms Bundle.program_exists
#print axioms Align.output_wire
#print axioms align_program
#print axioms concrete

end GI.Verification.FirstAlignAudit
