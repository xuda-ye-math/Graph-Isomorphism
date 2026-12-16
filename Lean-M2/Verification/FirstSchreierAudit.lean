import GIMachine.First.Schreier.Solver

/-!
# Checks of the paired Schreier cell procedure

The expanded specification fixes the search direction, order of all
corrections and reply encoding. The examples use concrete directional
arrays, including a four-cycle whose square stabilizes the row.
-/

namespace GI.Verification.FirstSchreierAudit

open GI.RAM.Window GI.RAM.First GraphIso GraphIso.Cost

theorem expanded {p x : ℕ} (ps : List (Table p × Table x)) (i j : Fin x) :
    let rs := Sift.orbitReps (action p x) i ps
    let generators := rs.flatMap fun r => (ps ++ ps.map (·⁻¹)).map fun a =>
      let g := r * a
      let y := g.2⁻¹ i
      let z := if y = i then 1 else
        (rs.find? (fun t => decide (t.2⁻¹ i = y))).getD 1
      PermData.ofPerm (g.1 * z.1⁻¹)
    let out := (rs.find? (fun g => decide (g.2⁻¹ i = j))).map fun w =>
      (PermData.ofPerm w.1⁻¹,p,generators,())
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote)
        (cellSolver.entry Ty.denote (input ps i j)) out tr ∧
      tr.localCost ≤ 16*(16+p+x+ps.length)^4 := by
  obtain ⟨tr,hr,hk,_⟩ := Schreier.entry_run ps i j
  rw [Trace.cost_empty] at hk
  simp only [answer,transport,Option.map_map,Sift.stabilizerList,Sift.schreierList,
    List.map_flatMap,List.map_map,Function.comp_def] at hr
  exact ⟨tr,hr,hk⟩

def cycle : Table 4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

def pair : Table 4 × Table 2 := (cycle,Equiv.swap 0 1)

def identity : PermData := (#[0,1,2,3],#[0,1,2,3])
def square : PermData := (#[2,3,0,1],#[2,3,0,1])
def inverse : PermData := (#[3,0,1,2],#[1,2,3,0])

theorem repeated :
    answer (transport [pair] 0 1) =
      some (inverse,4,[identity,square,square,identity],()) := by
  simp only [transport,reps,Sift.stabilizerList,Sift.orbitReps,Fintype.card_fin]
  decide

theorem failure :
    answer (transport ([] : List (Table 0 × Table 2)) 0 1) = none := by
  simp only [transport,reps,Sift.stabilizerList,Sift.orbitReps,Fintype.card_fin]
  decide

theorem direction :
    let c : Table 3 := Equiv.swap 0 1 * Equiv.swap 1 2
    (answer (transport [(c,c)] 0 1)).map Prod.fst =
      some (#[1,2,0],#[2,0,1]) := by
  simp only [transport,reps,Sift.stabilizerList,Sift.orbitReps,Fintype.card_fin]
  decide

#print axioms expanded
#print axioms cellSolver
#print axioms repeated
#print axioms failure
#print axioms direction

end GI.Verification.FirstSchreierAudit
