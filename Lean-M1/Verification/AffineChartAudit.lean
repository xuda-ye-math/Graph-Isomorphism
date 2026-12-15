import GIMachine.First.Affine.Chart.Install
import GIMachine.First.Affine.Chart.Letters.Job
import GIMachine.First.Affine.Single.Letters.Compute

/-!
# Independent checks for the affine chart and its orientation action

The destination and the normalizer correction must compose in
right action order. We check both laws in the ambient group, without
using the numbered or alternating permutation actions. We also check
the exact output subgroup and its strict decrease at a radical step.
-/

namespace GI.Verify.AffineChart

open GI.RAM GI.RAM.First GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

variable (z : Chart.Job) (i : z.w.Index) (g h : z.x.P)

theorem destination_eq (j : z.w.Index) :
    z.destination i g = j ↔ z.w.moved (z.w.pos j) = z.w.moved (z.w.pos i * g) := by
  constructor
  · rintro rfl
    exact z.index_eq _
  · intro he
    exact z.w.unique ((z.index_eq _).trans he.symm)

theorem destination_one : z.destination i 1 = i := by
  rw [destination_eq,mul_one]

theorem destination_mul :
    z.destination i (g * h) = z.destination (z.destination i g) h := by
  apply (destination_eq z i (g * h) _).mpr
  rw [(destination_eq z _ h _).mp rfl,← mul_assoc]
  have e := congrArg (fun u => z.step.context.shifts.act u h)
    ((destination_eq z i g _).mp rfl)
  exact (z.step.context.shifts.act_mul _ _ _).trans
    (e.trans (z.step.context.shifts.act_mul _ _ _).symm)

theorem normalizer_mul :
    z.normalizer i (g * h) = z.normalizer i g * z.normalizer (z.destination i g) h := by
  unfold Chart.Job.normalizer
  rw [destination_mul]
  group

theorem signs (j : Fin 2) :
    Label.Letters.signCode ((-1 : ℤˣ) * Label.Letters.signCode.symm j) ≠ j := by
  fin_cases j <;> decide

variable {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

theorem output_group (K : Node z.x) (ku : z.U.group ≤ K.group) :
    let c := z.column r aut
    let out := (c.centralize K).gens
    listGroup out = K.group ⊓ ChiefStep.centralizer z.B.group z.U.group ∧
    z.B.group ≤ listGroup out ∧ listGroup out < K.group ∧ out.length ≤ z.x.b ^ 2 := by
  intro c out
  have he : listGroup out = (c.centralize K).group := (c.centralize K).generated
  rw [he]
  exact ⟨rfl,le_inf (z.step.chief.strict.le.trans ku) c.contains,c.centralize_lt K ku,
    (c.centralize K).length⟩

include r aut in
theorem visible_output (hc : Chart.Locate.CandidatesComputer) {α : Type}
    {Γ : Formula.Context α} (v : α → Chart.Job) (hv : Chart.Input Γ v)
    (K : ∀ j, Node (v j).x) (hk : Image.Given Γ (fun j => (v j).x) K)
    (ku : ∀ j, (v j).U.group ≤ (K j).group) :
    ∃ out : ∀ j, List (v j).x.P, Image.Visible Γ (fun j => (v j).x) out ∧
      ∀ j, listGroup (out j) = (K j).group ⊓
          ChiefStep.centralizer (v j).B.group (v j).U.group ∧
        (v j).B.group ≤ listGroup (out j) ∧ listGroup (out j) < (K j).group ∧
        (out j).length ≤ (v j).x.b ^ 2 := by
  have machine := Chart.of_action r aut
    (Chart.with_letters r aut (Chart.Letters.computerWith hc aut))
  exact ⟨fun j => (((v j).column r aut).centralize (K j)).gens,
    machine.run (fun j => (v j).hd) (fun j => (v j).x) (fun j => (v j).B)
      (fun j => (v j).U) K (fun j => (v j).step) hv.data hv.lower hv.upper hk,
    fun j => output_group (v j) r aut (K j) (ku j)⟩

#print axioms Chart.Transport.move_single
#print axioms Chart.Transport.target
#print axioms Chart.Transport.transport
#print axioms Chart.Job.selected_small
#print axioms Chart.Job.selected_large
#print axioms Chart.Job.small_point
#print axioms Chart.Job.large_point
#print axioms Chart.route
#print axioms Chart.small_table
#print axioms Chart.large_table
#print axioms Chart.compile
#print axioms Chart.kernel
#print axioms Chart.of_action
#print axioms Chart.with_letters
#print axioms Single.Letters.signed
#print axioms Single.Letters.sign_count
#print axioms Single.Letters.sign_value
#print axioms Single.Letters.signed_marked
#print axioms Single.Letters.natural_marked
#print axioms destination_eq
#print axioms destination_one
#print axioms destination_mul
#print axioms normalizer_mul
#print axioms signs
#print axioms output_group
#print axioms visible_output

end GI.Verify.AffineChart
