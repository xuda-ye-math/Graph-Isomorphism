import GIMachine.First.Lift.Solver
import GIMachine.First.Return.Caller
import GITheory.Group.Quotient

/-!
# Checks of first-coordinate recovery

The exact trace bill charges one table construction. The machine sees
only the first coordinate of each requested output, even when the same
permutation occurs more than once.
-/

namespace GI.Verification.FirstLiftAudit

open GraphIso GraphIso.Cost GI.RAM GI.RAM.Window GI.RAM.First

theorem expanded {p x : ℕ} (ps ys : List (Window.Table p × Window.Table x))
    (inj : ∀ a ∈ listGroup ps, ∀ b ∈ listGroup ps, a.1 = b.1 → a = b)
    (inside : ∀ g ∈ ys, g ∈ listGroup ps) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote)
        (Lift.solver.entry Ty.denote (p,x,columns ps,ys.map (fun g => PermData.ofPerm g.1)))
        (columns ys) tr ∧
      tr.localCost ≤ Sims.buildCost (p+x) ps.length + ps.length*(20*(p+x)+18) +
        ys.length*(p*(12*(p+x)+22)+16*x+15) + 15*(p+x)+4*p+31 ∧
      tr.localCost ≤ 24*(16+p+x+ps.length+ys.length)^6 := by
  obtain ⟨tr,hr,hk,_⟩ := Lift.entry_run ps ys (fun a ha b hb => inj a ha b hb) inside
  rw [Trace.cost_empty] at hk
  rw [Lift.input,List.map_map] at hr
  refine ⟨tr,hr,hk.trans ?_,hk.trans (Lift.bound _ _ _ _).1⟩
  unfold Lift.batchFee Lift.fee
  exact le_of_eq (by ring)

def c : Window.Table 3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem arrays :
    PermData.ofPerm (Lift.block 3 2 (c,Equiv.swap 0 1)) =
      (#[1,2,0,4,3],#[2,0,1,4,3]) := by decide

def g : Window.Table 3 × Window.Table 3 := (c,c)

theorem repeated :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote)
        (Lift.solver.entry Ty.denote
          (3,3,columns [g],[PermData.ofPerm c⁻¹,PermData.ofPerm c,PermData.ofPerm c⁻¹]))
        (columns [g⁻¹,g,g⁻¹]) tr ∧ tr.localCost ≤ 24*26^6 := by
  have hd : listGroup [g] ≤ GI.diagonal (Window.Table 3) := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain rfl : y = g := List.mem_singleton.mp hy
    exact rfl
  have hg : g ∈ listGroup [g] := Subgroup.subset_closure (List.mem_singleton.mpr rfl)
  have hi : g⁻¹ ∈ listGroup [g] := (listGroup [g]).inv_mem hg
  obtain ⟨tr,hr,_,hk⟩ := expanded [g] [g⁻¹,g,g⁻¹] (by
    intro a ha b hb e
    exact Prod.ext e (((GI.mem_diagonal a).mp (hd ha)).symm.trans
      (e.trans ((GI.mem_diagonal b).mp (hd hb))))) (by simp [hg,hi])
  exact ⟨tr,hr,hk⟩

theorem empty_blocks :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote)
        (Lift.solver.entry Ty.denote (0,0,[],[(#[],#[])]))
        [((#[],#[]),(#[],#[]))] tr ∧ tr.localCost ≤ 24*17^6 := by
  obtain ⟨tr,hr,_,hk⟩ := expanded ([] : List (Window.Table 0 × Window.Table 0)) [1]
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (by simp)
  exact ⟨tr,hr,hk⟩

theorem literal_program (slot k : ℕ) (hs : slot < k) :
    ∃ (program : Program) (A e : ℕ),
      ∀ (w : Graph.Payload) (xs : w.Items), w.FaithfulFirst →
        (∀ y ∈ xs, y ∈ listGroup w.body.1) → xs.length ≤ w.p^2 →
        ∀ s, s.reg slot = w.headerColumns ++ (Codec.permutation w.p).list.put (xs.map Prod.fst) →
          (∀ i, k ≤ i → s.reg i = []) →
          RunsTo program s (s.set slot (w.output xs)) (A * (w.encode.length+2)^e) :=
  ⟨_,_,_,Return.caller_run Lift.solver slot k hs⟩

#print axioms Lift.solver
#print axioms expanded
#print axioms arrays
#print axioms repeated
#print axioms empty_blocks
#print axioms literal_program

end GI.Verification.FirstLiftAudit
