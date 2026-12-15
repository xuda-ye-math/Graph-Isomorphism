import Isomorphism.First.Quartic.Radical.Bounds
import Isomorphism.First.Quartic.Radical.Power
import Isomorphism.First.Quartic.Radical.Bridge

/-!
# Joining the listed plan and table interpreter

The initial compiler reads the common action and the two generator
names. The resulting plan is framed separately from the action header.
The interpreter receives the unchanged rectangular grid alongside it.
-/

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic GI.RAM.Formula GI.Tables

namespace Call

variable {r : Rates} (v : Call r)

def request := Codec.nat.put v.W ++
  First.Labels.pair (Restriction.shared v.R v.P) (Restriction.names v.R v.z)

def header := First.Labels.pair v.D.header (Codec.nat.put v.W ++ Restriction.shared v.R v.P)

def profile := LabelScheme.profile v.R v.plan

def envelope := Restriction.envelope v.R v.side v.side v.c v.header v.profile

end Call

variable (r : Rates)

def Profiles := First.Labels.Transform (Call.request (r := r)) Call.profile

def Interpreter := Active.Run (Call.B (r := r)) Call.envelope Call.output Call.log

variable {r}

theorem envelope (h : Profiles r) :
    First.Labels.Transform (fun v : Call r => v.withCount (allowance v.j)) Call.envelope := by
  intro α Γ e w
  unfold Call.withCount at w
  obtain ⟨ha,hw⟩ := First.Labels.readNat w
  have hv := Call.visible e hw
  have hW : Num Γ (fun i => (e i).W) :=
    First.Quartic.Transitive.budget_num r.operation hv.size hv.p hv.n hv.k ha
  have req : Word Γ (fun i => (e i).request) :=
    hW.put.append (First.Labels.writePair hv.shared hv.names)
  have head : Word Γ (fun i => (e i).header) :=
    First.Labels.writePair hv.domain (hW.put.append hv.shared)
  exact First.Labels.writePair head (First.Labels.writePair (h e req) hv.rect)

private theorem join {ι : Type} (B : ι → Active.Base) (x y z o : ι → Bits)
    (l : ∀ i, List (B i).Request)
    (run : Active.Run B x y (fun _ => [])) (prep : First.Labels.Transform y z)
    (solve : Active.Run B z o l) : Active.Run B x o l :=
  (run.before (z := z) prep).seq solve

theorem evaluates (hp : Profiles r) (hi : Interpreter r) : Evaluates r :=
  join (Call.B (r := r)) Call.paired (fun v => v.withCount (allowance v.j))
    Call.envelope Call.output Call.log (Call.power r) (envelope hp) hi

theorem single (hp : Profiles r) (hi : Interpreter r) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Quartic.headerSpec r)) :=
  compiled (evaluates hp hi)

end GI.Quartic.Table.Transitive
