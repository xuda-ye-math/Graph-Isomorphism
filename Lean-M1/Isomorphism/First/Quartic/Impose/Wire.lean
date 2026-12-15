import Isomorphism.First.Quartic.Impose.Interface
import Isomorphism.First.Quartic.Tables.Projection
import Isomorphism.First.Caller.Listed.Trials
import GIMachine.First.Quartic.Impose.Regroup

/-!
# Wires and exact logs of the cell loop

Removing the auxiliary presentation does not change the projected
subgroup or the order of the three constraints in any cell. Each
cell on the ambient table gives precisely the subgroup reply and log
when the request bounds are enlarged again.
-/

namespace GI.Quartic.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic.Impose GI.Tables
open GI.Quartic.Table.Intersections

variable {r : Rates} (j : Case r) {m : ℕ}
    (cs : Fin m → Fin m → List (Answer j.x.acting))

def project (z : Answer j.x.acting) : Cell j.w.p :=
  z.map (GeneratorCoset.project j.x.scope.base.action)

def request : Request :=
  ⟨j.w.p,m,project j (Orbit.start j.scope.base),fun a b => (cs a b).map (project j)⟩

def sheet (grid : j.Grid m) : Sheet :=
  ⟨j.w.p,m,fun a b => project j (grid a b)⟩

theorem request_input : (request j cs).input = input j cs := rfl

theorem sheet_output (grid : j.Grid m) : (sheet j grid).output = output j grid := rfl

def select (i : Fin m × Fin m) := j.scope.operands (cs i.1 i.2)

abbrev ambientCall (i : Fin m × Fin m) :=
  ListedBlock.call j.hd j.w j.h j.hf j.Inner (select j cs i)

theorem packed_eq (l : List (Answer j.x.acting)) :
    packed (project j (Orbit.start j.scope.base)) (l.map (project j)) =
      Driver.frame (First.Listed.bundle j.R (j.scope.operands l)) := by
  rw [packed,frames,← List.map_reverse,List.flatMap_map,Intersections.bundle]
  rfl

theorem request_output :
    (request j cs).output = Codec.nat.put j.w.p ++ (Codec.nat.put m ++
      First.Listed.trials j.R (select j cs) (Layer.pairs m)) := by
  simp only [Request.output,Request.trials,request,packed_eq,First.Listed.trials,
    Layer.pairs,List.product,List.flatMap_assoc,List.flatMap_map]
  rfl

theorem output_at (a b : Fin m) :
    j.answer ((call j cs).run j.g a b) =
      Orbits.wire j.w j.h j.hf ((ambientCall j cs (a,b)).run (replies j.g)) := by
  rw [call,Fixed.matrix_apply]
  exact (projection j.scope (cs a b) j.g j.hd j.valid).1.symm

theorem sheet_flat :
    (sheet j ((call j cs).run j.g)).flat =
      (Layer.pairs m).flatMap fun i =>
        Orbits.wire j.w j.h j.hf ((ambientCall j cs i).run (replies j.g)) := by
  change ((List.finRange m).flatMap fun a => (List.finRange m).flatMap fun b =>
    j.answer ((call j cs).run j.g a b)) = _
  rw [Layer.pairs,List.product,List.flatMap_assoc]
  simp only [List.flatMap_map,output_at]

theorem sheet_input :
    (sheet j ((call j cs).run j.g)).input =
      Codec.nat.put j.w.p ++ (Codec.nat.put m ++ ((Layer.pairs m).flatMap fun i =>
        Orbits.wire j.w j.h j.hf ((ambientCall j cs i).run (replies j.g)))) := by
  rw [Sheet.input,sheet_flat]
  rfl

theorem log_eq :
    ((Layer.pairs m).flatMap fun i => (ambientCall j cs i).requests (replies j.g)).map
      includeTask = (call j cs).requests j.g := by
  rw [call,Fixed.matrix,Query.requests_bind,Query.requests,List.append_nil,
    Collect.requests,List.map_flatMap]
  exact congrArg (fun f => (Layer.pairs m).flatMap f) (funext fun i =>
    (projection j.scope (cs i.1 i.2) j.g j.hd j.valid).2)

end GI.Quartic.Table.Lower.ImposeBlock
