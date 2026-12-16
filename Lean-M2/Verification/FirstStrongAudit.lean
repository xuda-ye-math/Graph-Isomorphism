import GIMachine.First.Atom.Strong.Domain

/-!
# Ordered residual search and strong generators

The first candidate is already represented and the next two are
distinct missing permutations. The second test uses generators which
both move zero but generate a nontrivial stabilizer of zero.
-/

namespace GI.Verification.FirstStrongAudit

open GI.RAM.First.Atom.Strong

abbrev P := Equiv.Perm (Fin 3)

def x : P := Equiv.swap 0 1

def y : P := Equiv.swap 0 2

def action := RightAction.ofPerm (MonoidHom.id P)

set_option maxRecDepth 4096 in
theorem order :
    (Sift.scan action [0] [] [1,x,y]).map (fun g => (g 0).val) = some 1 ∧
    (Sift.scan action [0] [] [1,y,x]).map (fun g => (g 0).val) = some 2 := by
  decide

set_option maxRecDepth 8192 in
theorem insertion :
    (Sift.repair action [0,1] [x,y]).map (fun g => ((g 0).val,(g 1).val)) = some (0,2) := by
  decide

theorem fixed_fuel (v : GI.RAM.First.Atom.View) (xs : List v.X) (s : List v.G) :
    let k := xs.length * Fintype.card v.X + 1
    rounds v xs s k = Sift.strongList v.D.ρ xs s ∧
    ∀ j ≤ k, ((Codec.permutation v.n).list.put ((rounds v xs s j).map v.act)).length ≤
      GI.RAM.First.Atom.Probe.space v.n (s.length+k) :=
  ⟨rounds_eq v xs s _, fun _ h => rounds_bound v xs s h⟩

#print axioms order
#print axioms insertion
#print axioms head_findSome
#print axioms missing_eq
#print axioms repair_eq
#print axioms failure_list
#print axioms missing
#print axioms scan
#print axioms repair
#print axioms fixed_fuel
#print axioms rebuild
#print axioms strongList

end GI.Verification.FirstStrongAudit

