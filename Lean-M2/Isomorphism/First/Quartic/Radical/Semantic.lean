import Isomorphism.First.Quartic.Radical.Bounds

/-!
# The local interpreter executes exactly the requested dialogue

The transitive solver places two setup charges before the same labelled
scheme. Neither charge changes the answer or appends a request. The
identity extension of the presentation also preserves the scoped action.
-/

namespace GI.Quartic.Table.Transitive.Call

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.Tables

variable {r : Rates} (v : Call r)

abbrev body := v.plan.run v.j.scope v.rate v.j.t v.hd v.side v.side v.c

theorem answer (a : Answer v.j.x.acting) : v.D.wire a = v.j.answer a := by
  simp only [D,Active.Domain.wire,Active.answer,B,Lower.Case.answer,AdjustedBlock.answer,
    Lower.Case.scope,Fixed.Power.scope,Fixed.Scope.base,Fixed.Scope.raw,Fixed.Power.presentation,
    Fixed.Power.extend]
  rfl

theorem output_eq : v.D.wire (v.body.run v.j.g) = v.output := by
  refine (v.answer (v.body.run v.j.g)).trans ?_
  simp only [output,command,Label.Orbit.transitive,Query.run,Label.Input.solve,body,
    plan,built,z,side]

theorem log_eq : v.body.requests v.j.g = v.log := by
  simp only [log,command,Label.Orbit.transitive,Query.requests,Label.Input.solve,body,
    plan,built,z,side]
  rfl

end GI.Quartic.Table.Transitive.Call
