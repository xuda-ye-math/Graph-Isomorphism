import Isomorphism.Quartic.Affine.Recognize.Coordinates

/-!
# Audit of the natural alternating action

Both output formulas below start with the ordered seed data alone.
The candidate list, marker, natural degree and factor generators are
all computed on the machine. No numerical order bound is assumed.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart

namespace Recognition.Audit

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {w : ∀ a, (x a).Seed} (h : Input Γ u x w)

include h in
theorem natural_action (hd : Num Γ d) (hc : ∀ a, (w a).Large ((w a).label 1))
    (g : ∀ a, (w a).labels.stabilizer ((w a).label 1))
    (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Num Γ (fun a => ((w a).recognize ((w a).label 1) (hc a)).n) ∧
    Scan.Table Γ (fun a => ((w a).recognize ((w a).label 1) (hc a)).letters
      ((w a).conjugation ((w a).label 1) (g a))) :=
  ⟨h.recognize_size hd h.factorGens hc,h.recognize_loop hd h.factorGens hc g hg⟩

#print axioms Locate.Subgroup.maximalComputer
#print axioms Locate.Branch.factorial_word
#print axioms Locate.Branch.find_degree
#print axioms Locate.Branch.limit_word
#print axioms Locate.branchComputer
#print axioms Locate.candidatesComputer
#print axioms generators
#print axioms kernel
#print axioms turn_project
#print axioms turn_act
#print axioms Input.recognition_lift
#print axioms Input.recognition_decode
#print axioms Input.recognition_ready
#print axioms Input.recognize_size
#print axioms Input.recognize_loop
#print axioms Input.recognize_loops
#print axioms Input.recognize_coordinates
#print axioms natural_action

end Recognition.Audit

end GI.RAM.First.Quartic.Inflation.Affine.Seed
