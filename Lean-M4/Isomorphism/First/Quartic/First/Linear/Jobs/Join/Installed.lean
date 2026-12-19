import GIReduce.Bound.Enumeration.Ordinary.Cells
import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Packet
import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Scale
import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Installed

/-!
# Starting every reached attachment with one uniform RAM program

The gate follows from the actual history. Its proof is used only to
identify the projected query. The RAM receives the unmodified attachment
packet and has no extra bit telling it that the table is correct.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width)
open GI.Quartic.Model.Installed (localPlan attachment_gate)
open GI.Quartic.Large.Linear.Jobs
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)

theorem attachment_projection :
    ∃ (p : ℕ → Program) (A b : ℕ), ∀ (main : GI.CFSG.Factors)
      (d : ℕ) (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ), a.credit ≤ N →
      ∀ (z : FullAttachment a.R (plan (localPlan base 0 0 d) 0) (width (localPlan base 0 0 d) 0))
        (hz : a.reached (.inr (.inr z))) (m : ℕ),
        Batch (p (4+m)) (OrdinaryRAM.slot (k := m) (d := d) (attachmentWord z))
          (OrdinaryRAM.slot (Join.projected z (attachment_gate base 0 main 0 a z hz)).encode)
          (A * N^b) := by
  obtain ⟨p,C,r,run⟩ := Join.project_program
  have price : Poly (fun n => C * (n+1)^r) := ⟨C,r,fun _ => le_rfl⟩
  obtain ⟨A,b,pay⟩ := attachment_cost price
  refine ⟨p,A,b,?_⟩
  intro main d hd a N hn z hz m u
  let q : Join.Valid := ⟨Join.Query.ofAttachment z,attachment_gate base 0 main 0 a z hz⟩
  exact (run (4+m) q u.base (fun j hj => u.ports.2 j (by omega))).mono
    (pay main d hd a N hn z)

end GI.Quartic.Model.Reduced.Installed
